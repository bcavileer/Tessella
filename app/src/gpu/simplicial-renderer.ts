import { createFrameBindGroup, createFrameBindGroupLayout, packFrameUniforms } from './frame-uniforms';
import { createPreferredCanvasSurface, type PreferredCanvasSurface } from './canvas-surface';
import { sharedWebGpuDevice, subscribeToWebGpuFailures } from './device';
import type { SliceGeometry3D } from './slice-4d';
import { SECTION_GLSL, SECTION_WGSL } from './section-shaders';

export interface SimplicialRenderer {
  readonly backend: 'webgpu' | 'webgl2';
  readonly fallbackReason: string | null;
  draw(geometry: SliceGeometry3D, viewProjection: Float32Array): void;
  destroy(): void;
}

interface BufferSlot {
  buffer: GPUBuffer | null;
  capacity: number;
}

function resizeGpuBuffer(
  device: GPUDevice,
  slot: BufferSlot,
  values: Float32Array,
  label: string,
): GPUBuffer | null {
  if (values.byteLength === 0) return null;
  if (!slot.buffer || values.byteLength > slot.capacity) {
    slot.buffer?.destroy();
    slot.capacity = Math.max(4, Math.ceil(values.byteLength / 4) * 4);
    slot.buffer = device.createBuffer({
      label,
      size: slot.capacity,
      usage: GPUBufferUsage.VERTEX | GPUBufferUsage.COPY_DST,
    });
  }
  device.queue.writeBuffer(slot.buffer, 0, values);
  return slot.buffer;
}

function compileShader(gl: WebGL2RenderingContext, type: number, source: string): WebGLShader {
  const shader = gl.createShader(type);
  if (!shader) throw new Error('Unable to allocate a WebGL2 shader.');
  gl.shaderSource(shader, source);
  gl.compileShader(shader);
  if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) {
    const message = gl.getShaderInfoLog(shader) ?? 'Unknown WebGL2 shader compilation error.';
    gl.deleteShader(shader);
    throw new Error(message);
  }
  return shader;
}

function createProgram(
  gl: WebGL2RenderingContext,
  vertexSource: string,
  fragmentSource: string,
): WebGLProgram {
  const vertex = compileShader(gl, gl.VERTEX_SHADER, vertexSource);
  const fragment = compileShader(gl, gl.FRAGMENT_SHADER, fragmentSource);
  const program = gl.createProgram();
  if (!program) {
    gl.deleteShader(vertex);
    gl.deleteShader(fragment);
    throw new Error('Unable to allocate a WebGL2 program.');
  }
  gl.attachShader(program, vertex);
  gl.attachShader(program, fragment);
  gl.linkProgram(program);
  const linked = Boolean(gl.getProgramParameter(program, gl.LINK_STATUS));
  const message = gl.getProgramInfoLog(program);
  gl.deleteShader(vertex);
  gl.deleteShader(fragment);
  if (!linked) {
    gl.deleteProgram(program);
    throw new Error(message || 'WebGL2 program linking failed.');
  }
  return program;
}

function createWebGpuRenderer(
  preferred: Extract<PreferredCanvasSurface, { backend: 'webgpu' }>,
  onFailure: (message: string) => void,
): Promise<SimplicialRenderer> {
  return sharedWebGpuDevice().then(async ({ device }) => {
    const module = device.createShaderModule({ label: '4D section surface and edge shader', code: SECTION_WGSL });
    const compilation = await module.getCompilationInfo();
    const errors = compilation.messages
      .filter((message) => message.type === 'error')
      .map((message) => `${message.lineNum}:${message.linePos} ${message.message}`);
    if (errors.length) throw new Error(errors.join('\n'));

    const frameLayout = createFrameBindGroupLayout(device);
    const pipelineLayout = device.createPipelineLayout({ bindGroupLayouts: [frameLayout] });
    const depthStencil: GPUDepthStencilState = {
      format: 'depth24plus',
      depthWriteEnabled: true,
      depthCompare: 'less',
    };
    const edgeDepthStencil: GPUDepthStencilState = {
      format: 'depth24plus',
      depthWriteEnabled: false,
      depthCompare: 'less-equal',
    };
    const target: GPUColorTargetState = { format: preferred.surface.format };
    const surfaceAttributes: GPUVertexAttribute[] = [
      { shaderLocation: 0, offset: 0, format: 'float32x3' },
      { shaderLocation: 1, offset: 12, format: 'float32x3' },
    ];
    const edgeAttributes: GPUVertexAttribute[] = [
      { shaderLocation: 0, offset: 0, format: 'float32x3' },
    ];
    const surfaceVertexLayout: GPUVertexBufferLayout = {
      arrayStride: 24,
      attributes: surfaceAttributes,
    };
    const edgeVertexLayout: GPUVertexBufferLayout = {
      arrayStride: 12,
      attributes: edgeAttributes,
    };
    const [surfacePipeline, edgePipeline] = await Promise.all([
      device.createRenderPipelineAsync({
        label: '4D section shaded faces',
        layout: pipelineLayout,
        vertex: { module, entryPoint: 'surfaceVertex', buffers: [surfaceVertexLayout] },
        fragment: { module, entryPoint: 'surfaceFragment', targets: [target] },
        primitive: { topology: 'triangle-list', cullMode: 'none' },
        depthStencil,
      }),
      device.createRenderPipelineAsync({
        label: '4D section ink edges',
        layout: pipelineLayout,
        vertex: { module, entryPoint: 'edgeVertex', buffers: [edgeVertexLayout] },
        fragment: { module, entryPoint: 'edgeFragment', targets: [target] },
        primitive: { topology: 'line-list' },
        depthStencil: edgeDepthStencil,
      }),
    ]);
    const uniforms = device.createBuffer({
      label: '4D section frame uniforms',
      size: 80,
      usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST,
    });
    const bindGroup = createFrameBindGroup(device, frameLayout, uniforms);
    const faces: BufferSlot = { buffer: null, capacity: 0 };
    const edges: BufferSlot = { buffer: null, capacity: 0 };
    let destroyed = false;
    const unsubscribe = subscribeToWebGpuFailures(device, onFailure);

    return {
      backend: 'webgpu',
      fallbackReason: null,
      draw(geometry, viewProjection) {
        if (destroyed) throw new Error('The 4D section renderer has been destroyed.');
        const frame = preferred.surface.frame();
        if (!frame) return;
        const faceBuffer = resizeGpuBuffer(device, faces, geometry.surfaceVertices, '4D section faces');
        const edgeBuffer = resizeGpuBuffer(device, edges, geometry.edgePositions, '4D section edges');
        device.queue.writeBuffer(
          uniforms, 0,
          packFrameUniforms(viewProjection, frame.size.width, frame.size.height, 0),
        );
        const encoder = device.createCommandEncoder({ label: '4D section frame' });
        const descriptor: GPURenderPassDescriptor = {
          colorAttachments: [{
            view: frame.colorView,
            clearValue: { r: 0.93, g: 0.92, b: 0.88, a: 1 },
            loadOp: 'clear',
            storeOp: 'store',
          } satisfies GPURenderPassColorAttachment],
          depthStencilAttachment: {
            view: frame.depthView,
            depthClearValue: 1,
            depthLoadOp: 'clear',
            depthStoreOp: 'store',
          },
        };
        const pass = encoder.beginRenderPass(descriptor);
        if (faceBuffer && geometry.surfaceVertices.length) {
          pass.setPipeline(surfacePipeline);
          pass.setBindGroup(0, bindGroup);
          pass.setVertexBuffer(0, faceBuffer);
          pass.draw(geometry.surfaceVertices.length / 6);
        }
        if (edgeBuffer && geometry.edgePositions.length) {
          pass.setPipeline(edgePipeline);
          pass.setBindGroup(0, bindGroup);
          pass.setVertexBuffer(0, edgeBuffer);
          pass.draw(geometry.edgePositions.length / 3);
        }
        pass.end();
        device.queue.submit([encoder.finish()]);
      },
      destroy() {
        if (destroyed) return;
        destroyed = true;
        unsubscribe();
        faces.buffer?.destroy();
        edges.buffer?.destroy();
        uniforms.destroy();
        preferred.surface.destroy();
      },
    };
  });
}

function createWebGlRenderer(
  preferred: Extract<PreferredCanvasSurface, { backend: 'webgl2' }>,
): SimplicialRenderer {
  const { gl } = preferred.surface;
  const surface = preferred.surface;
  const surfaceProgram = createProgram(gl, SECTION_GLSL.surfaceVertex, SECTION_GLSL.surfaceFragment);
  let edgeProgram: WebGLProgram;
  try {
    edgeProgram = createProgram(gl, SECTION_GLSL.edgeVertex, SECTION_GLSL.edgeFragment);
  } catch (error) {
    gl.deleteProgram(surfaceProgram);
    throw error;
  }
  const faceBuffer = gl.createBuffer();
  const edgeBuffer = gl.createBuffer();
  if (!faceBuffer || !edgeBuffer) {
    gl.deleteProgram(surfaceProgram);
    gl.deleteProgram(edgeProgram);
    surface.destroy();
    throw new Error('Unable to allocate WebGL2 section buffers.');
  }
  const surfaceMatrix = gl.getUniformLocation(surfaceProgram, 'viewProjection');
  const edgeMatrix = gl.getUniformLocation(edgeProgram, 'viewProjection');
  gl.enable(gl.DEPTH_TEST);
  gl.depthFunc(gl.LEQUAL);
  gl.disable(gl.CULL_FACE);

  return {
    backend: 'webgl2',
    fallbackReason: preferred.fallbackReason,
    draw(geometry, viewProjection) {
      const size = surface.beginFrame();
      if (!size) return;
      gl.clearColor(0.93, 0.92, 0.88, 1);
      gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
      if (geometry.surfaceVertices.length) {
        gl.useProgram(surfaceProgram);
        gl.uniformMatrix4fv(surfaceMatrix, false, viewProjection);
        gl.bindBuffer(gl.ARRAY_BUFFER, faceBuffer);
        gl.bufferData(gl.ARRAY_BUFFER, geometry.surfaceVertices, gl.DYNAMIC_DRAW);
        gl.enableVertexAttribArray(0);
        gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 24, 0);
        gl.enableVertexAttribArray(1);
        gl.vertexAttribPointer(1, 3, gl.FLOAT, false, 24, 12);
        gl.drawArrays(gl.TRIANGLES, 0, geometry.surfaceVertices.length / 6);
      }
      if (geometry.edgePositions.length) {
        gl.useProgram(edgeProgram);
        gl.uniformMatrix4fv(edgeMatrix, false, viewProjection);
        gl.bindBuffer(gl.ARRAY_BUFFER, edgeBuffer);
        gl.bufferData(gl.ARRAY_BUFFER, geometry.edgePositions, gl.DYNAMIC_DRAW);
        gl.enableVertexAttribArray(0);
        gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 12, 0);
        gl.drawArrays(gl.LINES, 0, geometry.edgePositions.length / 3);
      }
    },
    destroy() {
      surface.destroy();
      gl.deleteBuffer(faceBuffer);
      gl.deleteBuffer(edgeBuffer);
      gl.deleteProgram(surfaceProgram);
      gl.deleteProgram(edgeProgram);
    },
  };
}

export async function createSimplicialRenderer(
  canvas: HTMLCanvasElement,
  onFailure: (message: string) => void,
): Promise<SimplicialRenderer> {
  const preferred = await createPreferredCanvasSurface(canvas, { label: '4D section' });
  try {
    if (preferred.backend === 'webgl2') return createWebGlRenderer(preferred);
    return await createWebGpuRenderer(preferred, onFailure);
  } catch (error) {
    preferred.surface.destroy();
    throw error;
  }
}
