import { e8CoxeterFrame, type E8Graph } from './e8-graph';
import { sharedWebGpuDevice, subscribeToWebGpuFailures } from '../gpu/webgpu-renderer';

export const E8_SHADER = /* wgsl */ `
struct View {
  x0: vec4f, x1: vec4f,
  y0: vec4f, y1: vec4f,
  transform: vec4f,
  marker: vec4f,
}
@group(0) @binding(0) var<uniform> view: View;

fn project(a: vec4f, b: vec4f) -> vec2f {
  return 0.5 * vec2f(dot(a, view.x0) + dot(b, view.x1),
                     dot(a, view.y0) + dot(b, view.y1));
}
@vertex fn edgeVertex(@location(0) a: vec4f, @location(1) b: vec4f) -> @builtin(position) vec4f {
  let p = project(a, b) * view.transform.xy + view.transform.zw;
  return vec4f(p, 0.0, 1.0);
}
@vertex fn pointVertex(@location(0) a: vec4f, @location(1) b: vec4f,
                      @builtin(vertex_index) corner: u32) -> @builtin(position) vec4f {
  let corners = array<vec2f, 6>(vec2f(-1.0,-1.0), vec2f(1.0,-1.0), vec2f(-1.0,1.0),
    vec2f(-1.0,1.0), vec2f(1.0,-1.0), vec2f(1.0,1.0));
  let p = project(a, b) * view.transform.xy + view.transform.zw + corners[corner] * view.marker.xy;
  return vec4f(p, 0.0, 1.0);
}
@fragment fn edgeFragment() -> @location(0) vec4f { return vec4f(0.20, 0.37, 0.53, 1.0); }
@fragment fn pointFragment() -> @location(0) vec4f { return vec4f(1.0, 0.76, 0.33, 1.0); }
`;

export interface E8View {
  zoom: number;
  panX: number;
  panY: number;
  showEdges: boolean;
}

export interface E8Renderer {
  draw(view: E8View): void;
  destroy(): void;
}

/** Upload the immutable graph once; view changes only update uniforms. */
export async function createE8Renderer(
  canvas: HTMLCanvasElement,
  graph: E8Graph,
  onFailure: (message: string) => void,
): Promise<E8Renderer> {
  const { device } = await sharedWebGpuDevice();
  const context = canvas.getContext('webgpu');
  if (!context) throw new Error('Unable to create a WebGPU canvas context.');
  const format = navigator.gpu.getPreferredCanvasFormat();
  const module = device.createShaderModule({ code: E8_SHADER });
  const info = await module.getCompilationInfo();
  const errors = info.messages.filter(message => message.type === 'error');
  if (errors.length) throw new Error(errors.map(message => message.message).join('\n'));

  const attributes: GPUVertexAttribute[] = [
    { shaderLocation: 0, offset: 0, format: 'float32x4' },
    { shaderLocation: 1, offset: 16, format: 'float32x4' },
  ];
  const target: GPUColorTargetState = { format };
  const pointLayout: GPUVertexBufferLayout = {
    arrayStride: 32, stepMode: 'instance', attributes,
  };
  const [lines, points] = await Promise.all([
    device.createRenderPipelineAsync({
      layout: 'auto',
      vertex: { module, entryPoint: 'edgeVertex', buffers: [{ arrayStride: 32, attributes }] },
      fragment: { module, entryPoint: 'edgeFragment', targets: [target] },
      primitive: { topology: 'line-list' },
    }),
    device.createRenderPipelineAsync({
      layout: 'auto',
      vertex: {
        module, entryPoint: 'pointVertex',
        buffers: [pointLayout],
      },
      fragment: { module, entryPoint: 'pointFragment', targets: [target] },
      primitive: { topology: 'triangle-list' },
    }),
  ]);
  context.configure({ device, format, alphaMode: 'opaque' });
  const roots = device.createBuffer({
    size: graph.roots.byteLength, usage: GPUBufferUsage.VERTEX | GPUBufferUsage.COPY_DST,
  });
  const edges = device.createBuffer({
    size: graph.edges.byteLength, usage: GPUBufferUsage.INDEX | GPUBufferUsage.COPY_DST,
  });
  const uniforms = device.createBuffer({
    size: 96, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST,
  });
  device.queue.writeBuffer(roots, 0, graph.roots);
  device.queue.writeBuffer(edges, 0, graph.edges);
  const bind = (pipeline: GPURenderPipeline) => device.createBindGroup({
    layout: pipeline.getBindGroupLayout(0),
    entries: [{ binding: 0, resource: { buffer: uniforms } }],
  });
  const lineBind = bind(lines);
  const pointBind = bind(points);
  const [xAxis, yAxis] = e8CoxeterFrame(graph);
  const values = new Float32Array(24);
  values.set(xAxis, 0);
  values.set(yAxis, 8);
  let destroyed = false;
  const unsubscribe = subscribeToWebGpuFailures(device, message => {
    if (!destroyed) onFailure(message);
  });

  return {
    draw(view) {
      if (destroyed) throw new Error('The E8 renderer has been destroyed.');
      const { width, height } = canvas;
      if (!width || !height) return;
      const scale = Math.min(width, height) * 0.27 * view.zoom;
      values[16] = 2 * scale / width;
      values[17] = -2 * scale / height;
      values[18] = 2 * view.panX / width;
      values[19] = -2 * view.panY / height;
      values[20] = 3 * window.devicePixelRatio * 2 / width;
      values[21] = 3 * window.devicePixelRatio * 2 / height;
      device.queue.writeBuffer(uniforms, 0, values);
      const encoder = device.createCommandEncoder();
      const attachment: GPURenderPassColorAttachment = {
        view: context.getCurrentTexture().createView(),
        clearValue: { r: 0.025, g: 0.055, b: 0.085, a: 1 },
        loadOp: 'clear',
        storeOp: 'store',
      };
      const pass = encoder.beginRenderPass({ colorAttachments: [attachment] });
      if (view.showEdges) {
        pass.setPipeline(lines);
        pass.setBindGroup(0, lineBind);
        pass.setVertexBuffer(0, roots);
        pass.setIndexBuffer(edges, 'uint16');
        pass.drawIndexed(graph.edges.length);
      }
      pass.setPipeline(points);
      pass.setBindGroup(0, pointBind);
      pass.setVertexBuffer(0, roots);
      pass.draw(6, graph.roots.length / 8);
      pass.end();
      device.queue.submit([encoder.finish()]);
    },
    destroy() {
      if (destroyed) return;
      destroyed = true;
      unsubscribe();
      context.unconfigure();
      void device.queue.onSubmittedWorkDone().then(
        () => { roots.destroy(); edges.destroy(); uniforms.destroy(); },
        () => { roots.destroy(); edges.destroy(); uniforms.destroy(); },
      );
    },
  };
}
