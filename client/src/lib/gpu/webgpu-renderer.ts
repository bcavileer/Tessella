import { performanceCapture } from '../performance-capture';
import { sampleGpuRender } from './gpu-timing';
import { hexRgb, rgbToHsl } from './gpu-color';
import { EDGE_BYTES, EDGE_QUAD_VERTICES, UNIFORM_BYTES, VERTEX_BYTES, WEBGPU_SAMPLE_COUNT } from './gpu-layout';
import { drawRanges, gpuUniforms, packedSceneBytes, visibleDrawRuns } from './gpu-packing';
import { containsGeometryBounds, geometryFrameBounds, sceneTileColorAt } from '@/lib/tilings/tiling-algorithms';
import { hexWindowForBounds } from './periodic-wgsl';
import type { HexWindow, PeriodicShaderAssets } from './periodic-wgsl';
import { generalPeriodicWindowForBounds } from './periodic-general-wgsl';
import type { GeneralPeriodicAssets, GeneralPeriodicWindow } from './periodic-general-wgsl';
import type { PeriodicTiling } from '../tilings/generator-boundary';
import type { GpuEnvironment, GpuRenderer, PackedScene } from './gpu-types';

const WGSL = `
struct Uniforms {
  view: vec4f,
  camera: vec4f,
  transform: vec4f,
  modes: vec4f,
  gridColor: vec4f,
};
struct VertexInput {
  @location(0) position: vec2f,
  @location(1) hsl: vec3f,
  @location(2) colorOffset: f32,
};
struct VertexOutput {
  @builtin(position) position: vec4f,
  @location(0) hsl: vec3f,
  @location(1) colorOffset: f32,
};
struct LineOutput {
  @builtin(position) position: vec4f,
  @location(0) side: f32,
};
@group(0) @binding(0) var<uniform> uniforms: Uniforms;
fn clipPosition(worldPosition: vec2f) -> vec4f {
  let local = (worldPosition + uniforms.camera.xy - uniforms.view.xy * 0.5) * uniforms.transform.z;
  let rotated = vec2f(
    local.x * uniforms.transform.x - local.y * uniforms.transform.y,
    local.x * uniforms.transform.y + local.y * uniforms.transform.x
  );
  let screen = rotated + uniforms.view.xy * 0.5;
  return vec4f(
    screen.x / uniforms.view.x * 2.0 - 1.0,
    1.0 - screen.y / uniforms.view.y * 2.0,
    0.0,
    1.0
  );
}
@vertex fn vertexMain(input: VertexInput) -> VertexOutput {
  var output: VertexOutput;
  output.position = clipPosition(input.position);
  output.hsl = input.hsl;
  output.colorOffset = input.colorOffset;
  return output;
}
// Corners reproduce the former per-vertex quad: (a,+) (b,+) (b,-) (a,+) (b,-) (a,-).
@vertex fn lineVertexMain(@builtin(vertex_index) corner: u32, @location(0) edge: vec4f) -> LineOutput {
  let useEnd = corner == 1u || corner == 2u || corner == 4u;
  let side = select(-1.0, 1.0, corner == 0u || corner == 1u || corner == 3u);
  let delta = edge.zw - edge.xy;
  let edgeLength = length(delta);
  var normal = vec2f(0.0);
  if (edgeLength > 0.0) {
    normal = vec2f(-delta.y, delta.x) / edgeLength;
  }
  let worldPosition = select(edge.xy, edge.zw, useEnd)
    + normal * side * ((uniforms.modes.z * 0.5 + 1.0 / uniforms.view.z) / uniforms.transform.z);
  var output: LineOutput;
  output.position = clipPosition(worldPosition);
  output.side = side;
  return output;
}
fn hslToRgb(hsl: vec3f) -> vec3f {
  let hue = fract(hsl.x);
  let chroma = (1.0 - abs(2.0 * hsl.z - 1.0)) * hsl.y;
  let x = chroma * (1.0 - abs(hue * 6.0 % 2.0 - 1.0));
  var rgb: vec3f;
  if (hue * 6.0 < 1.0) {
    rgb = vec3f(chroma, x, 0.0);
  } else if (hue * 6.0 < 2.0) {
    rgb = vec3f(x, chroma, 0.0);
  } else if (hue * 6.0 < 3.0) {
    rgb = vec3f(0.0, chroma, x);
  } else if (hue * 6.0 < 4.0) {
    rgb = vec3f(0.0, x, chroma);
  } else if (hue * 6.0 < 5.0) {
    rgb = vec3f(x, 0.0, chroma);
  } else {
    rgb = vec3f(chroma, 0.0, x);
  }
  return rgb + vec3f(hsl.z - chroma * 0.5);
}
@fragment fn lineFragmentMain(input: LineOutput) -> @location(0) vec4f {
  let lineDistance = input.side * (uniforms.modes.z * 0.5 + 1.0 / uniforms.view.z);
  let pixelWidth = max(fwidth(lineDistance), 0.00001);
  let coverage = clamp((uniforms.modes.z * 0.5 - lineDistance) / pixelWidth + 0.5, 0.0, 1.0)
    - clamp((-uniforms.modes.z * 0.5 - lineDistance) / pixelWidth + 0.5, 0.0, 1.0);
  // Each shared edge is drawn once; match the coverage of the two overlapping strokes Canvas draws.
  return vec4f(hslToRgb(uniforms.gridColor.xyz), coverage * (2.0 - coverage));
}
@fragment fn fragmentMain(input: VertexOutput) -> @location(0) vec4f {
  var hue = input.hsl.x;
  if (uniforms.modes.x > 0.5) {
    let stagger = select(0.0, input.colorOffset, uniforms.modes.x > 1.5);
    hue = fract(hue + uniforms.transform.w + stagger);
  }
  var lightness = input.hsl.z;
  if (uniforms.modes.x > 0.5 && input.hsl.y == 0.0) {
    lightness = clamp(lightness + 0.2 * sin(hue * 6.283185307), 0.0, 1.0);
  }
  return vec4f(hslToRgb(vec3f(hue, input.hsl.y, lightness)), 1.0);
}
`;

const PERIODIC_ENTRY_POINTS = `
struct HexData {
  window: vec4i,
  parameters: vec4f,
  color: vec4f,
};
@group(0) @binding(1) var<uniform> hex: HexData;
fn hexIndex(instance: u32) -> vec2i {
  let countJ = u32(hex.window.z);
  return vec2i(hex.window.x + i32(instance / countJ), hex.window.y + i32(instance % countJ));
}
fn hexVertex(cell: vec2i, vertex: u32) -> vec2f {
  if (hex.parameters.z > 0.5) {
    return hex_pointy_vertex(cell.x, cell.y, vertex, hex.parameters.x);
  }
  return hex_flat_vertex(cell.x, cell.y, vertex, hex.parameters.x);
}
@vertex fn hexFill(@builtin(vertex_index) vertex: u32, @builtin(instance_index) instance: u32) -> VertexOutput {
  let cell = hexIndex(instance);
  let center = (hexVertex(cell, 0u) + hexVertex(cell, 3u)) * 0.5;
  let edge = vertex / 3u;
  let corner = vertex % 3u;
  var position = center;
  if (corner != 0u) {
    let original = hexVertex(cell, (edge + corner - 1u) % 6u);
    position = center + (original - center) * hex.parameters.y;
  }
  var output: VertexOutput;
  output.position = clipPosition(position);
  output.hsl = hex.color.xyz;
  output.colorOffset = 0.0;
  return output;
}
@vertex fn hexLine(@builtin(vertex_index) corner: u32, @builtin(instance_index) instance: u32) -> LineOutput {
  let cell = hexIndex(instance / 3u);
  let edge = instance % 3u;
  let a = hexVertex(cell, edge);
  let b = hexVertex(cell, edge + 1u);
  let useEnd = corner == 1u || corner == 2u || corner == 4u;
  let side = select(-1.0, 1.0, corner == 0u || corner == 1u || corner == 3u);
  let delta = b - a;
  let edgeLength = length(delta);
  var normal = vec2f(0.0);
  if (edgeLength > 0.0) { normal = vec2f(-delta.y, delta.x) / edgeLength; }
  let worldPosition = select(a, b, useEnd)
    + normal * side * ((uniforms.modes.z * 0.5 + 1.0 / uniforms.view.z) / uniforms.transform.z);
  var output: LineOutput;
  output.position = clipPosition(worldPosition);
  output.side = side;
  return output;
}
`;

const GENERAL_PERIODIC_ENTRY_POINTS = `
struct PeriodicData {
  window: vec4i,
  frame: vec4f,
  parameters: vec4f,
  color0: vec4f,
  color1: vec4f,
  color2: vec4f,
};
@group(0) @binding(1) var<uniform> periodic: PeriodicData;
fn periodicCell(instance: u32) -> vec2i {
  let countJ = u32(periodic.window.z);
  return vec2i(periodic.window.x + i32(instance / countJ), periodic.window.y + i32(instance % countJ));
}
fn periodicPoint(cell: vec2i, tile: u32, vertex: u32) -> vec2f {
  let p = periodic_vertex(cell.x, cell.y, tile, vertex, periodic.parameters.y);
  return vec2f(periodic.frame.x * p.x + periodic.frame.y * p.y,
    periodic.frame.z * p.x + periodic.frame.w * p.y);
}
fn periodicCenter(cell: vec2i, tile: u32, count: u32) -> vec2f {
  var center = vec2f(0.0);
  for (var index = 0u; index < count; index++) {
    center += periodicPoint(cell, tile, index);
  }
  return center / f32(count);
}
@vertex fn periodicFill(@builtin(vertex_index) vertex: u32, @builtin(instance_index) instance: u32) -> VertexOutput {
  let tileCount = u32(periodic.window.w);
  let tile = instance % tileCount;
  let cell = periodicCell(instance / tileCount);
  let info = periodic_tile_info(tile);
  let center = periodicCenter(cell, tile, info.x);
  let edge = vertex / 3u;
  let corner = vertex % 3u;
  var position = center;
  if (edge < info.x && corner != 0u) {
    let original = periodicPoint(cell, tile, (edge + corner - 1u) % info.x);
    position = center + (original - center) * periodic.parameters.x;
  }
  var color = periodic.color0.xyz;
  if (info.y == 1u) { color = periodic.color1.xyz; }
  if (info.y == 2u) { color = periodic.color2.xyz; }
  var output: VertexOutput;
  output.position = clipPosition(position);
  output.hsl = color;
  output.colorOffset = 0.0;
  return output;
}
@vertex fn periodicLine(@builtin(vertex_index) corner: u32, @builtin(instance_index) instance: u32) -> LineOutput {
  let edgeCount = u32(periodic.parameters.z);
  let cell = periodicCell(instance / edgeCount);
  let owned = periodic_owned_edge(instance % edgeCount);
  let count = periodic_tile_info(owned.x).x;
  let a = periodicPoint(cell, owned.x, owned.y);
  let b = periodicPoint(cell, owned.x, (owned.y + 1u) % count);
  let useEnd = corner == 1u || corner == 2u || corner == 4u;
  let side = select(-1.0, 1.0, corner == 0u || corner == 1u || corner == 3u);
  let delta = b - a;
  let edgeLength = length(delta);
  var normal = vec2f(0.0);
  if (edgeLength > 0.0) { normal = vec2f(-delta.y, delta.x) / edgeLength; }
  let position = select(a, b, useEnd)
    + normal * side * ((uniforms.modes.z * 0.5 + 1.0 / uniforms.view.z) / uniforms.transform.z);
  var output: LineOutput;
  output.position = clipPosition(position);
  output.side = side;
  return output;
}
`;

function prepareWebGpuCapture(
  device: GPUDevice, encoder: GPUCommandEncoder, texture: GPUTexture,
  format: GPUTextureFormat, width: number, height: number,
): () => Promise<Uint8ClampedArray> {
  const bytesPerRow = Math.ceil((width * 4) / 256) * 256;
  const readback = device.createBuffer({
    size: bytesPerRow * height, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ,
  });
  encoder.copyTextureToBuffer({ texture }, { buffer: readback, bytesPerRow }, { width, height });
  return async () => {
    let mappedBuffer = false;
    try {
      await readback.mapAsync(GPUMapMode.READ);
      mappedBuffer = true;
      const mapped = new Uint8Array(readback.getMappedRange());
      const result = new Uint8ClampedArray(width * height * 4);
      for (let y = 0; y < height; y++) {
        for (let x = 0; x < width; x++) {
          const source = y * bytesPerRow + x * 4;
          const target = (y * width + x) * 4;
          if (format === 'bgra8unorm') {
            result[target] = mapped[source + 2];
            result[target + 1] = mapped[source + 1];
            result[target + 2] = mapped[source];
            result[target + 3] = mapped[source + 3];
          } else {
            result.set(mapped.subarray(source, source + 4), target);
          }
        }
      }
      return result;
    } finally {
      if (mappedBuffer) readback.unmap();
      readback.destroy();
    }
  };
}

function vertexBufferWithinLimit(device: GPUDevice, bytes: number): void {
  const limit = device.limits?.maxBufferSize;
  if (limit && bytes > limit) {
    const mib = (value: number) => (value / 2 ** 20).toFixed(1);
    throw new Error(`Scene too large for WebGPU: ${mib(bytes)} MiB of geometry exceeds the ${mib(limit)} MiB buffer limit.`);
  }
}

let sharedWebGpuAdapter: Promise<GPUAdapter> | null = null;
let sharedWebGpu: Promise<{ adapter: GPUAdapter; device: GPUDevice }> | null = null;
interface WebGpuPipelines {
  fill: GPURenderPipeline;
  line: GPURenderPipeline;
}
const sharedWebGpuPipelines = new WeakMap<
  GPUDevice,
  Map<GPUTextureFormat, Promise<WebGpuPipelines>>
>();
const sharedWebGpuFailureListeners = new WeakMap<
  GPUDevice,
  Set<(message: string) => void>
>();

export async function sharedWebGpuDevice(
  allowFallbackAdapter = true,
): Promise<{ adapter: GPUAdapter; device: GPUDevice }> {
  if (!sharedWebGpuAdapter) {
    sharedWebGpuAdapter = (async () => {
      if (!navigator.gpu) throw new Error('WebGPU is unavailable.');
      const adapter = await navigator.gpu.requestAdapter({ powerPreference: 'high-performance' });
      if (!adapter) throw new Error('No WebGPU adapter is available.');
      return adapter;
    })().catch((error) => {
      sharedWebGpuAdapter = null;
      throw error;
    });
  }
  const adapter = await sharedWebGpuAdapter;
  if (!allowFallbackAdapter && adapter.info.isFallbackAdapter) {
    throw new Error('WebGPU selected a software fallback adapter for interactive rendering.');
  }
  if (!sharedWebGpu) {
    sharedWebGpu = (async () => {
      const requiredFeatures: GPUFeatureName[] =
        adapter.features.has('timestamp-query') ? ['timestamp-query'] : [];
      // The default 256 MiB buffer limit is below large animated scenes on many GPUs.
      const maxBufferSize = adapter.limits?.maxBufferSize;
      const device = await adapter.requestDevice({
        requiredFeatures,
        ...(maxBufferSize ? { requiredLimits: { maxBufferSize } } : {}),
      });
      device.lost.then(() => {
        sharedWebGpu = null;
        // A lost device can invalidate its adapter; request a fresh one next time.
        sharedWebGpuAdapter = null;
      });
      return { adapter, device };
    })().catch((error) => {
      sharedWebGpu = null;
      throw error;
    });
  }
  return sharedWebGpu;
}

function sharedWebGpuPipeline(
  device: GPUDevice,
  format: GPUTextureFormat,
): Promise<WebGpuPipelines> {
  let pipelines = sharedWebGpuPipelines.get(device);
  if (!pipelines) {
    pipelines = new Map();
    sharedWebGpuPipelines.set(device, pipelines);
  }
  const existing = pipelines.get(format);
  if (existing) return existing;

  const promise = (async () => {
    const module = device.createShaderModule({ code: WGSL });
    const compilation = await module.getCompilationInfo();
    const errors = compilation.messages.filter((message) => message.type === 'error');
    if (errors.length) throw new Error(errors.map((message) => message.message).join('\n'));

    const vertexLayout: GPUVertexBufferLayout = {
      arrayStride: VERTEX_BYTES,
      attributes: [
        { shaderLocation: 0, offset: 0, format: 'float32x2' },
        { shaderLocation: 1, offset: 8, format: 'float32x3' },
        { shaderLocation: 2, offset: 20, format: 'float32' },
      ] as GPUVertexAttribute[],
    };
    const edgeLayout: GPUVertexBufferLayout = {
      arrayStride: EDGE_BYTES,
      stepMode: 'instance',
      attributes: [{ shaderLocation: 0, offset: 0, format: 'float32x4' }] as GPUVertexAttribute[],
    };
    const colorTarget: GPUColorTargetState = {
      format,
      blend: {
        color: { srcFactor: 'src-alpha', dstFactor: 'one-minus-src-alpha' },
        alpha: { srcFactor: 'one', dstFactor: 'one-minus-src-alpha' },
      },
    };
    const [fill, line] = await Promise.all([
      device.createRenderPipelineAsync({
        layout: 'auto',
        vertex: { module, entryPoint: 'vertexMain', buffers: [vertexLayout] },
        fragment: { module, entryPoint: 'fragmentMain', targets: [colorTarget] },
        primitive: { topology: 'triangle-list' },
        multisample: { count: WEBGPU_SAMPLE_COUNT },
      }),
      device.createRenderPipelineAsync({
        layout: 'auto',
        vertex: { module, entryPoint: 'lineVertexMain', buffers: [edgeLayout] },
        fragment: { module, entryPoint: 'lineFragmentMain', targets: [colorTarget] },
        primitive: { topology: 'triangle-list' },
        multisample: { count: WEBGPU_SAMPLE_COUNT },
      }),
    ]);
    return { fill, line };
  })().catch((error) => {
    pipelines?.delete(format);
    throw error;
  });
  pipelines.set(format, promise);
  return promise;
}

export async function warmWebGpuRenderer(allowFallbackAdapter = true): Promise<void> {
  const { device } = await sharedWebGpuDevice(allowFallbackAdapter);
  await sharedWebGpuPipeline(device, navigator.gpu.getPreferredCanvasFormat());
}

export function subscribeToWebGpuFailures(
  device: GPUDevice,
  listener: (message: string) => void,
): () => void {
  let listeners = sharedWebGpuFailureListeners.get(device);
  if (!listeners) {
    listeners = new Set();
    sharedWebGpuFailureListeners.set(device, listeners);
    device.lost.then((info) => {
      if (info.reason === 'destroyed') return;
      const message = `WebGPU device lost: ${info.message || info.reason}`;
      listeners?.forEach((subscriber) => subscriber(message));
    });
    device.addEventListener('uncapturederror', (event) => {
      const message = `WebGPU error: ${event.error.message}`;
      listeners?.forEach((subscriber) => subscriber(message));
    });
  }
  listeners.add(listener);
  return () => listeners?.delete(listener);
}

export async function createWebGpuRenderer(
  canvas: HTMLCanvasElement,
  packed: PackedScene,
  width: number,
  height: number,
  diagnostics: string[],
  allowFallbackAdapter = true,
  allowCapture = false,
): Promise<GpuRenderer & { environment: Partial<GpuEnvironment> }> {
  const { adapter, device } = await sharedWebGpuDevice(allowFallbackAdapter);
  const features = adapter.features.has('timestamp-query');
  const info = adapter.info;
  const environment: Partial<GpuEnvironment> = {
    webgpuVendor: info.vendor,
    webgpuArchitecture: info.architecture,
    webgpuDescription: info.description,
    webgpuFallbackAdapter: info.isFallbackAdapter,
    webgpuTimestampQuery: features,
  };
  const context = canvas.getContext('webgpu');
  if (!context) throw new Error('Unable to create a WebGPU canvas context.');
  const format = navigator.gpu.getPreferredCanvasFormat();
  // Hardware swap-chain textures reject copyTextureToBuffer unless COPY_SRC is requested.
  context.configure({
    device,
    format,
    alphaMode: 'opaque',
    usage: allowCapture
      ? GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC
      : GPUTextureUsage.RENDER_ATTACHMENT,
  });
  const pipelines = await sharedWebGpuPipeline(device, format);
  // Vertex buffers grow but never shrink; zero-sized scenes still get a valid buffer.
  const createGeometryBuffer = (bytes: number) => {
    vertexBufferWithinLimit(device, bytes);
    return device.createBuffer({
      size: Math.max(bytes, 4),
      usage: GPUBufferUsage.VERTEX | GPUBufferUsage.COPY_DST,
    });
  };
  const retire = (buffer: GPUBuffer) => {
    void device.queue.onSubmittedWorkDone().then(() => buffer.destroy(), () => buffer.destroy());
  };
  let vertexBuffer = createGeometryBuffer(packed.vertices.byteLength);
  let edgeBuffer = createGeometryBuffer(packed.edges.byteLength);
  const upload = (scene: PackedScene, initial: boolean) => {
    if (scene.vertices.byteLength > vertexBuffer.size) {
      const next = createGeometryBuffer(scene.vertices.byteLength);
      retire(vertexBuffer);
      vertexBuffer = next;
    }
    if (scene.edges.byteLength > edgeBuffer.size) {
      const next = createGeometryBuffer(scene.edges.byteLength);
      retire(edgeBuffer);
      edgeBuffer = next;
    }
    const uploadStart = performanceCapture.isRecording() ? performance.now() : null;
    device.queue.writeBuffer(vertexBuffer, 0, scene.vertices);
    device.queue.writeBuffer(edgeBuffer, 0, scene.edges);
    if (uploadStart !== null) performanceCapture.event('upload-submission', {
      durationMs: performance.now() - uploadStart,
      detail: { renderer: 'webgpu', bytes: packedSceneBytes(scene), initial },
    }, performance.timeOrigin + uploadStart);
  };
  upload(packed, true);
  const uniformBuffer = device.createBuffer({
    size: UNIFORM_BYTES,
    usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST,
  });
  // 'auto' layouts are pipeline-specific, so each pipeline gets its own bind group.
  const bindGroupFor = (pipeline: GPURenderPipeline) => device.createBindGroup({
    layout: pipeline.getBindGroupLayout(0),
    entries: [{ binding: 0, resource: { buffer: uniformBuffer } }],
  });
  const fillBindGroup = bindGroupFor(pipelines.fill);
  const lineBindGroup = bindGroupFor(pipelines.line);
  let multisampleTexture: GPUTexture | null = null;
  let capturePromise: Promise<Uint8ClampedArray> | null = null;
  let destroyed = false;
  let geometry = drawRanges(packed);
  let failureMessage: string | null = null;
  const failureListeners = new Set<(message: string) => void>();
  const unsubscribeFailures = subscribeToWebGpuFailures(device, (message) => {
    if (destroyed) return;
    failureMessage = message;
    diagnostics.push(message);
    failureListeners.forEach((listener) => listener(message));
  });

  return {
    environment,
    draw(options, capture = false) {
      if (destroyed) throw new Error('The WebGPU renderer has been destroyed.');
      device.queue.writeBuffer(uniformBuffer, 0, gpuUniforms(
        options, width, height, Math.min(canvas.width / width, canvas.height / height), geometry.origin,
      ));
      const encoder = device.createCommandEncoder();
      const currentTexture = context.getCurrentTexture();
      if (!multisampleTexture ||
          multisampleTexture.width !== currentTexture.width ||
          multisampleTexture.height !== currentTexture.height) {
        multisampleTexture?.destroy();
        multisampleTexture = device.createTexture({
          size: { width: currentTexture.width, height: currentTexture.height },
          format,
          sampleCount: WEBGPU_SAMPLE_COUNT,
          usage: GPUTextureUsage.RENDER_ATTACHMENT,
        });
      }
      const grout = hexRgb(options.renderStyle.groutColor);
      const msaaView = multisampleTexture.createView();
      const clearValue = { r: grout[0], g: grout[1], b: grout[2], a: 1 };
      const drawLines = options.renderStyle.gridVisible && geometry.edgeCount > 0;
      const runs = visibleDrawRuns(geometry, options, width, height);
      const timing = sampleGpuRender(device, 'standard-render', drawLines ? ['fill', 'lines'] : ['fill'], {
        drawnTriangleVertices: runs.reduce((sum, run) => sum + run.vertexCount, 0),
        drawnEdges: drawLines ? runs.reduce((sum, run) => sum + run.edgeCount, 0) : 0,
        drawRuns: runs.length,
      });
      try {
        // Sampled frames split fill and lines into two timed passes; the multisample
        // contents are stored between them so the resolved image is unchanged.
        const split = timing !== null && drawLines;
        const fillAttachment: GPURenderPassColorAttachment = split
          ? { view: msaaView, clearValue, loadOp: 'clear', storeOp: 'store' }
          : { view: msaaView, resolveTarget: currentTexture.createView(), clearValue, loadOp: 'clear', storeOp: 'discard' };
        let pass = encoder.beginRenderPass({
          colorAttachments: [fillAttachment],
          ...(timing ? { timestampWrites: timing.passWrites(0) } : {}),
        });
        pass.setPipeline(pipelines.fill);
        pass.setBindGroup(0, fillBindGroup);
        pass.setVertexBuffer(0, vertexBuffer);
        for (const run of runs) {
          if (run.vertexCount) pass.draw(run.vertexCount, 1, run.firstVertex);
        }
        if (split && timing) {
          pass.end();
          pass = encoder.beginRenderPass({
            colorAttachments: [{
              view: msaaView, resolveTarget: currentTexture.createView(), loadOp: 'load', storeOp: 'discard',
            } satisfies GPURenderPassColorAttachment],
            timestampWrites: timing.passWrites(1),
          });
        }
        if (drawLines) {
          pass.setPipeline(pipelines.line);
          pass.setBindGroup(0, lineBindGroup);
          pass.setVertexBuffer(0, edgeBuffer);
          for (const run of runs) {
            if (run.edgeCount) pass.draw(EDGE_QUAD_VERTICES, run.edgeCount, 0, run.firstEdge);
          }
        }
        pass.end();
        timing?.resolve(encoder);
        if (capture) {
          const readCapture = prepareWebGpuCapture(device, encoder, currentTexture, format, canvas.width, canvas.height);
          device.queue.submit([encoder.finish()]);
          timing?.read();
          capturePromise = readCapture();
          return;
        }
        device.queue.submit([encoder.finish()]);
        timing?.read();
      } catch (error) {
        timing?.cancel(error);
        throw error;
      }
    },
    updateScene(next) {
      if (destroyed) throw new Error('The WebGPU renderer has been destroyed.');
      upload(next, false);
      geometry = drawRanges(next);
    },
    subscribeFailure(listener) {
      failureListeners.add(listener);
      return () => failureListeners.delete(listener);
    },
    async capture() {
      return capturePromise ? capturePromise : null;
    },
    async flush() {
      await device.queue.onSubmittedWorkDone();
    },
    destroy() {
      if (destroyed) return;
      destroyed = true;
      unsubscribeFailures();
      failureListeners.clear();
      multisampleTexture?.destroy();
      void device.queue.onSubmittedWorkDone().then(
        () => {
          vertexBuffer.destroy();
          edgeBuffer.destroy();
          uniformBuffer.destroy();
        },
        () => {
          vertexBuffer.destroy();
          edgeBuffer.destroy();
          uniformBuffer.destroy();
        },
      );
    },
    failure() {
      return failureMessage;
    },
  };
}

const periodicPipelines = new WeakMap<GPUDevice, Map<string, Promise<WebGpuPipelines>>>();

async function periodicPipeline(
  device: GPUDevice, format: GPUTextureFormat, shader: string, general = false,
): Promise<WebGpuPipelines> {
  let cache = periodicPipelines.get(device);
  if (!cache) {
    cache = new Map();
    periodicPipelines.set(device, cache);
  }
  const key = `${format}:${general}:${shader}`;
  const existing = cache.get(key);
  if (existing) return existing;
  const promise = (async () => {
    const module = device.createShaderModule({
      code: `${WGSL}\n${shader}\n${general ? GENERAL_PERIODIC_ENTRY_POINTS : PERIODIC_ENTRY_POINTS}`,
    });
    const errors = (await module.getCompilationInfo()).messages.filter((message) => message.type === 'error');
    if (errors.length) throw new Error(errors.map((message) => message.message).join('\n'));
    const target: GPUColorTargetState = {
      format,
      blend: {
        color: { srcFactor: 'src-alpha', dstFactor: 'one-minus-src-alpha' },
        alpha: { srcFactor: 'one', dstFactor: 'one-minus-src-alpha' },
      },
    };
    const [fill, line] = await Promise.all([
      device.createRenderPipelineAsync({
        layout: 'auto', vertex: { module, entryPoint: general ? 'periodicFill' : 'hexFill' },
        fragment: { module, entryPoint: 'fragmentMain', targets: [target] },
        primitive: { topology: 'triangle-list' }, multisample: { count: WEBGPU_SAMPLE_COUNT },
      }),
      device.createRenderPipelineAsync({
        layout: 'auto', vertex: { module, entryPoint: general ? 'periodicLine' : 'hexLine' },
        fragment: { module, entryPoint: 'lineFragmentMain', targets: [target] },
        primitive: { topology: 'triangle-list' }, multisample: { count: WEBGPU_SAMPLE_COUNT },
      }),
    ]);
    return { fill, line };
  })().catch((error) => {
    cache?.delete(key);
    throw error;
  });
  cache.set(key, promise);
  return promise;
}

export async function createWebGpuPeriodicRenderer(
  canvas: HTMLCanvasElement, window: HexWindow, assets: PeriodicShaderAssets,
  width: number, height: number, diagnostics: string[], allowFallbackAdapter = false,
  allowCapture = false,
): Promise<GpuRenderer & { environment: Partial<GpuEnvironment> }> {
  const { adapter, device } = await sharedWebGpuDevice(allowFallbackAdapter);
  const format = navigator.gpu.getPreferredCanvasFormat();
  const pipelines = await periodicPipeline(device, format, assets.shader);
  const context = canvas.getContext('webgpu');
  if (!context) throw new Error('Unable to create a WebGPU canvas context.');
  context.configure({
    device, format, alphaMode: 'opaque',
    usage: allowCapture ? GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC : GPUTextureUsage.RENDER_ATTACHMENT,
  });
  const uniformBuffer = device.createBuffer({ size: UNIFORM_BYTES, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
  const hexBuffer = device.createBuffer({ size: 48, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
  const bindGroupFor = (pipeline: GPURenderPipeline) => device.createBindGroup({
    layout: pipeline.getBindGroupLayout(0),
    entries: [
      { binding: 0, resource: { buffer: uniformBuffer } },
      { binding: 1, resource: { buffer: hexBuffer } },
    ],
  });
  const fillBindGroup = bindGroupFor(pipelines.fill);
  const lineBindGroup = bindGroupFor(pipelines.line);
  let multisampleTexture: GPUTexture | null = null;
  let capturePromise: Promise<Uint8ClampedArray> | null = null;
  let destroyed = false;
  let failureMessage: string | null = null;
  const listeners = new Set<(message: string) => void>();
  const unsubscribe = subscribeToWebGpuFailures(device, (message) => {
    if (destroyed) return;
    failureMessage = message;
    diagnostics.push(message);
    listeners.forEach((listener) => listener(message));
  });
  return {
    environment: {
      webgpuVendor: adapter.info.vendor, webgpuArchitecture: adapter.info.architecture,
      webgpuDescription: adapter.info.description, webgpuFallbackAdapter: adapter.info.isFallbackAdapter,
      webgpuTimestampQuery: adapter.features.has('timestamp-query'),
    },
    draw(options, capture = false) {
      if (destroyed) throw new Error('The WebGPU periodic renderer has been destroyed.');
      const ratio = Math.min(canvas.width / width, canvas.height / height);
      const pad = options.renderStyle.gridVisible ? options.renderStyle.gridWidth + 4 : 2;
      const frame = geometryFrameBounds(options, width, height, pad, pad);
      if (!containsGeometryBounds(window.bounds, frame)) {
        throw new Error('Hexagonal shader view is outside its prepared coverage.');
      }
      const visible = hexWindowForBounds(
        options, frame, assets.metadata,
      );
      if (!visible) throw new Error('Hexagonal shader view exceeds the supported precision range.');
      device.queue.writeBuffer(uniformBuffer, 0, gpuUniforms(options, width, height, ratio, visible.origin));
      const data = new ArrayBuffer(48);
      new Int32Array(data, 0, 4).set([visible.minI, visible.minJ, visible.countJ, 0]);
      const staticOptions = options.motion
        ? { ...options, motion: { ...options.motion, colors: 'off' as const, colorPhase: 0 } }
        : options;
      const color = rgbToHsl(sceneTileColorAt(staticOptions, 0, 0, 0));
      new Float32Array(data, 16, 8).set([
        options.tileSize / 2, 1 - Math.max(0, Math.min(0.9, options.renderStyle.groutWidth)),
        visible.pointy ? 1 : 0, 0, ...color, 0,
      ]);
      device.queue.writeBuffer(hexBuffer, 0, data);
      const texture = context.getCurrentTexture();
      if (!multisampleTexture || multisampleTexture.width !== texture.width ||
          multisampleTexture.height !== texture.height) {
        multisampleTexture?.destroy();
        multisampleTexture = device.createTexture({
          size: { width: texture.width, height: texture.height }, format,
          sampleCount: WEBGPU_SAMPLE_COUNT, usage: GPUTextureUsage.RENDER_ATTACHMENT,
        });
      }
      const grout = hexRgb(options.renderStyle.groutColor);
      const encoder = device.createCommandEncoder();
      const pass = encoder.beginRenderPass({
        colorAttachments: [{
          view: multisampleTexture.createView(), resolveTarget: texture.createView(),
          clearValue: { r: grout[0], g: grout[1], b: grout[2], a: 1 }, loadOp: 'clear', storeOp: 'discard',
        } satisfies GPURenderPassColorAttachment],
      });
      pass.setPipeline(pipelines.fill);
      pass.setBindGroup(0, fillBindGroup);
      pass.draw(18, visible.countI * visible.countJ);
      if (options.renderStyle.gridVisible) {
        pass.setPipeline(pipelines.line);
        pass.setBindGroup(0, lineBindGroup);
        pass.draw(EDGE_QUAD_VERTICES, visible.countI * visible.countJ * 3);
      }
      pass.end();
      const readCapture = capture
        ? prepareWebGpuCapture(device, encoder, texture, format, canvas.width, canvas.height) : null;
      device.queue.submit([encoder.finish()]);
      capturePromise = readCapture ? readCapture() : null;
    },
    updateScene() { throw new Error('A periodic renderer cannot accept packed geometry.'); },
    subscribeFailure(listener) { listeners.add(listener); return () => listeners.delete(listener); },
    async capture() { return capturePromise; },
    async flush() { await device.queue.onSubmittedWorkDone(); },
    destroy() {
      if (destroyed) return;
      destroyed = true;
      unsubscribe();
      listeners.clear();
      multisampleTexture?.destroy();
      void device.queue.onSubmittedWorkDone().then(
        () => { uniformBuffer.destroy(); hexBuffer.destroy(); },
        () => { uniformBuffer.destroy(); hexBuffer.destroy(); },
      );
    },
    failure() { return failureMessage; },
  };
}

export async function createWebGpuGeneralPeriodicRenderer(
  canvas: HTMLCanvasElement, type: PeriodicTiling, window: GeneralPeriodicWindow, assets: GeneralPeriodicAssets,
  width: number, height: number, diagnostics: string[], allowFallbackAdapter = false,
  allowCapture = false,
): Promise<GpuRenderer & { environment: Partial<GpuEnvironment> }> {
  const { adapter, device } = await sharedWebGpuDevice(allowFallbackAdapter);
  const format = navigator.gpu.getPreferredCanvasFormat();
  const pipelines = await periodicPipeline(device, format, assets.shader, true);
  const context = canvas.getContext('webgpu');
  if (!context) throw new Error('Unable to create a WebGPU canvas context.');
  context.configure({
    device, format, alphaMode: 'opaque',
    usage: allowCapture ? GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC : GPUTextureUsage.RENDER_ATTACHMENT,
  });
  const uniformBuffer = device.createBuffer({ size: UNIFORM_BYTES, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
  const periodicBuffer = device.createBuffer({ size: 96, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
  const bindGroupFor = (pipeline: GPURenderPipeline) => device.createBindGroup({
    layout: pipeline.getBindGroupLayout(0),
    entries: [
      { binding: 0, resource: { buffer: uniformBuffer } },
      { binding: 1, resource: { buffer: periodicBuffer } },
    ],
  });
  const fillBindGroup = bindGroupFor(pipelines.fill);
  const lineBindGroup = bindGroupFor(pipelines.line);
  let multisampleTexture: GPUTexture | null = null;
  let capturePromise: Promise<Uint8ClampedArray> | null = null;
  let destroyed = false;
  let failureMessage: string | null = null;
  const listeners = new Set<(message: string) => void>();
  const unsubscribe = subscribeToWebGpuFailures(device, (message) => {
    if (destroyed) return;
    failureMessage = message;
    diagnostics.push(message);
    listeners.forEach((listener) => listener(message));
  });
  return {
    environment: {
      webgpuVendor: adapter.info.vendor, webgpuArchitecture: adapter.info.architecture,
      webgpuDescription: adapter.info.description, webgpuFallbackAdapter: adapter.info.isFallbackAdapter,
      webgpuTimestampQuery: adapter.features.has('timestamp-query'),
    },
    draw(options, capture = false) {
      if (destroyed) throw new Error('The WebGPU periodic renderer has been destroyed.');
      const ratio = Math.min(canvas.width / width, canvas.height / height);
      const pad = options.renderStyle.gridVisible ? options.renderStyle.gridWidth + 4 : 2;
      const frame = geometryFrameBounds(options, width, height, pad, pad);
      if (!containsGeometryBounds(window.bounds, frame)) {
        throw new Error('Periodic shader view is outside its prepared coverage.');
      }
      const visible = generalPeriodicWindowForBounds(type, options, frame, assets.metadata);
      if (!visible) throw new Error('Periodic shader view exceeds its supported resource or precision range.');
      device.queue.writeBuffer(uniformBuffer, 0, gpuUniforms(options, width, height, ratio, visible.origin));
      const data = new ArrayBuffer(96);
      new Int32Array(data, 0, 4).set([visible.minI, visible.minJ, visible.countJ, assets.metadata.tiles.length]);
      const values = new Float32Array(data, 16);
      values.set(visible.frame.slice(0, 4), 0);
      values.set([
        1 - Math.max(0, Math.min(0.9, options.renderStyle.groutWidth)),
        options.patternParams?.truncationLevel ?? 1, assets.metadata.edgeCount, 0,
      ], 4);
      const staticOptions = options.motion
        ? { ...options, motion: { ...options.motion, colors: 'off' as const, colorPhase: 0 } }
        : options;
      for (let kind = 0; kind < 3; kind++) {
        values.set([...rgbToHsl(sceneTileColorAt(staticOptions, 0, 0, kind)), 0], 8 + kind * 4);
      }
      device.queue.writeBuffer(periodicBuffer, 0, data);
      const texture = context.getCurrentTexture();
      if (!multisampleTexture || multisampleTexture.width !== texture.width ||
          multisampleTexture.height !== texture.height) {
        multisampleTexture?.destroy();
        multisampleTexture = device.createTexture({
          size: { width: texture.width, height: texture.height }, format,
          sampleCount: WEBGPU_SAMPLE_COUNT, usage: GPUTextureUsage.RENDER_ATTACHMENT,
        });
      }
      const grout = hexRgb(options.renderStyle.groutColor);
      const encoder = device.createCommandEncoder();
      const pass = encoder.beginRenderPass({
        colorAttachments: [{
          view: multisampleTexture.createView(), resolveTarget: texture.createView(),
          clearValue: { r: grout[0], g: grout[1], b: grout[2], a: 1 }, loadOp: 'clear', storeOp: 'discard',
        } satisfies GPURenderPassColorAttachment],
      });
      pass.setPipeline(pipelines.fill);
      pass.setBindGroup(0, fillBindGroup);
      const cells = visible.countI * visible.countJ;
      pass.draw(Math.max(...assets.metadata.tiles.map((tile) => tile.length)) * 3,
        cells * assets.metadata.tiles.length);
      if (options.renderStyle.gridVisible) {
        pass.setPipeline(pipelines.line);
        pass.setBindGroup(0, lineBindGroup);
        pass.draw(EDGE_QUAD_VERTICES, cells * assets.metadata.edgeCount);
      }
      pass.end();
      const readCapture = capture
        ? prepareWebGpuCapture(device, encoder, texture, format, canvas.width, canvas.height) : null;
      device.queue.submit([encoder.finish()]);
      capturePromise = readCapture ? readCapture() : null;
    },
    updateScene() { throw new Error('A periodic renderer cannot accept packed geometry.'); },
    subscribeFailure(listener) { listeners.add(listener); return () => listeners.delete(listener); },
    async capture() { return capturePromise; },
    async flush() { await device.queue.onSubmittedWorkDone(); },
    destroy() {
      if (destroyed) return;
      destroyed = true;
      unsubscribe();
      listeners.clear();
      multisampleTexture?.destroy();
      void device.queue.onSubmittedWorkDone().then(
        () => { uniformBuffer.destroy(); periodicBuffer.destroy(); },
        () => { uniformBuffer.destroy(); periodicBuffer.destroy(); },
      );
    },
    failure() { return failureMessage; },
  };
}