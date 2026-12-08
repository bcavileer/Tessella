import { Bounds } from '@/lib/tilings/geometry';
import { PenroseSubdivisionPlan, Tri } from '@/lib/tilings/penrose';
import { GpuRenderer } from '@/lib/gpu-renderer';
import { RenderOptions, sceneTileColor } from '@/lib/tiling-algorithms';

const TRI_BYTES = 28;
const MAX_WAVE_TRIANGLES = 300_000;
let computeDevicePromise: Promise<{ adapter: GPUAdapter; device: GPUDevice }> | null = null;
const computePipelines = new WeakMap<GPUDevice, Promise<{
  compute: GPUComputePipeline;
  finalize: GPUComputePipeline;
  dispatch: GPUComputePipeline;
  draw: GPURenderPipeline;
  format: GPUTextureFormat;
}>>();

async function computeDevice(): Promise<{ adapter: GPUAdapter; device: GPUDevice }> {
  if (!computeDevicePromise) {
    computeDevicePromise = (async () => {
      if (!navigator.gpu) throw new Error('WebGPU is unavailable.');
      const adapter = await navigator.gpu.requestAdapter({ powerPreference: 'high-performance' });
      if (!adapter) throw new Error('No WebGPU adapter is available.');
      const requiredFeatures: GPUFeatureName[] =
        adapter.features.has('timestamp-query') ? ['timestamp-query'] : [];
      const device = await adapter.requestDevice({ requiredFeatures });
      device.lost.then(() => { computeDevicePromise = null; });
      return { adapter, device };
    })().catch((error) => {
      computeDevicePromise = null;
      throw error;
    });
  }
  return computeDevicePromise;
}

export interface PenroseComputeResult {
  halfTileCount: number;
  computeMs: number;
  setupMs: number;
  pipelineMs: number;
  uploadMs: number;
  waitMs: number;
  readbackMs: number;
  timestampQuerySupported: boolean;
  timestampTicks: bigint | null;
  limits: {
    maxStorageBufferBindingSize: number;
    maxBufferSize: number;
    maxComputeWorkgroupsPerDimension: number;
  };
  capacity: number;
  drawBenchmark(options: { width: number; height: number; panX: number; panY: number; zoom: number; rotation: number }): Promise<{
    submissionMs: number;
    completionMs: number;
    nonBackgroundPixels: number;
  }>;
  renderer: GpuRenderer;
  destroy(): void;
}

function packTriangles(tris: Tri[], origin: { x: number; y: number }): ArrayBuffer {
  const bytes = new ArrayBuffer(tris.length * TRI_BYTES);
  const view = new DataView(bytes);
  tris.forEach((tri, index) => {
    const offset = index * TRI_BYTES;
    view.setUint32(offset, tri.type, true);
    view.setFloat32(offset + 4, tri.a.x - origin.x, true);
    view.setFloat32(offset + 8, tri.a.y - origin.y, true);
    view.setFloat32(offset + 12, tri.b.x - origin.x, true);
    view.setFloat32(offset + 16, tri.b.y - origin.y, true);
    view.setFloat32(offset + 20, tri.c.x - origin.x, true);
    view.setFloat32(offset + 24, tri.c.y - origin.y, true);
  });
  return bytes;
}

const COMPUTE_SHADER = `
struct HalfTri {
  kind: u32,
  ax: f32,
  ay: f32,
  bx: f32,
  by: f32,
  cx: f32,
  cy: f32,
};
struct Params {
  variant: u32,
  capacity: u32,
  inversePhi: f32,
  padding: f32,
  boundsMin: vec2f,
  boundsMax: vec2f,
};
@group(0) @binding(0) var<uniform> params: Params;
@group(0) @binding(1) var<storage, read> inputCount: u32;
@group(0) @binding(2) var<storage, read> inputTris: array<HalfTri>;
@group(0) @binding(3) var<storage, read_write> outputCount: atomic<u32>;
@group(0) @binding(4) var<storage, read_write> outputTris: array<HalfTri>;

fn intersects(a: HalfTri, boundsMin: vec2f, boundsMax: vec2f) -> bool {
  let minX = min(a.ax, min(a.bx, a.cx));
  let minY = min(a.ay, min(a.by, a.cy));
  let maxX = max(a.ax, max(a.bx, a.cx));
  let maxY = max(a.ay, max(a.by, a.cy));
  return maxX >= boundsMin.x && minX <= boundsMax.x &&
    maxY >= boundsMin.y && minY <= boundsMax.y;
}

fn emit(a: HalfTri) {
  if (!intersects(a, params.boundsMin, params.boundsMax)) {
    return;
  }
  let offset = atomicAdd(&outputCount, 1u);
  if (offset < params.capacity) {
    outputTris[offset] = a;
  }
}

fn tri(
  kind: u32,
  a: vec2f,
  b: vec2f,
  c: vec2f,
) -> HalfTri {
  return HalfTri(kind, a.x, a.y, b.x, b.y, c.x, c.y);
}

fn point(t: HalfTri, corner: u32) -> vec2f {
  if (corner == 0u) {
    return vec2f(t.ax, t.ay);
  }
  if (corner == 1u) {
    return vec2f(t.bx, t.by);
  }
  return vec2f(t.cx, t.cy);
}

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) id: vec3u) {
  let index = id.x;
  if (index >= inputCount) {
    return;
  }
  let t = inputTris[index];
  let a = point(t, 0u);
  let b = point(t, 1u);
  let c = point(t, 2u);
  if (params.variant == 0u) {
    if (t.kind == 0u) {
      let p = mix(a, b, params.inversePhi);
      emit(tri(0u, c, p, b));
      emit(tri(1u, p, c, a));
    } else {
      let q = mix(b, a, params.inversePhi);
      let r = mix(b, c, params.inversePhi);
      emit(tri(1u, r, c, a));
      emit(tri(1u, q, r, b));
      emit(tri(0u, r, q, a));
    }
  } else {
    if (t.kind == 0u) {
      let q = mix(a, b, params.inversePhi);
      let r = mix(b, c, params.inversePhi);
      emit(tri(1u, r, q, b));
      emit(tri(0u, q, a, r));
      emit(tri(0u, c, a, r));
    } else {
      let p = mix(c, a, params.inversePhi);
      emit(tri(1u, b, p, a));
      emit(tri(0u, p, c, b));
    }
  }
}
`;

const FINALIZE_SHADER = `
struct IndirectArgs {
  vertexCount: u32,
  instanceCount: u32,
  firstVertex: u32,
  firstInstance: u32,
};
@group(0) @binding(0) var<storage, read> triangleCount: u32;
@group(0) @binding(1) var<storage, read_write> indirect: IndirectArgs;
@compute @workgroup_size(1)
fn main() {
  indirect = IndirectArgs(min(triangleCount, ${MAX_WAVE_TRIANGLES}u) * 3u, 1u, 0u, 0u);
}
`;

const DISPATCH_SHADER = `
struct DispatchArgs {
  x: u32,
  y: u32,
  z: u32,
};
@group(0) @binding(0) var<storage, read> triangleCount: u32;
@group(0) @binding(1) var<storage, read_write> dispatch: DispatchArgs;
@compute @workgroup_size(1)
fn main() {
  dispatch = DispatchArgs((triangleCount + 63u) / 64u, 1u, 1u);
}
`;

const DRAW_SHADER = `
struct HalfTri {
  kind: u32,
  ax: f32,
  ay: f32,
  bx: f32,
  by: f32,
  cx: f32,
  cy: f32,
};
struct DrawUniforms {
  view: vec4f,
  camera: vec4f,
  transform: vec4f,
  style: vec4f,
  grout: vec4f,
  colors0: vec4f,
  colors1: vec4f,
};
struct VertexOut {
  @builtin(position) position: vec4f,
  @location(0) bary: vec3f,
  @location(1) @interpolate(flat) kind: u32,
};
@group(0) @binding(0) var<storage, read> tris: array<HalfTri>;
@group(0) @binding(1) var<uniform> uniforms: DrawUniforms;
@vertex fn vertexMain(@builtin(vertex_index) vertex: u32) -> VertexOut {
  let t = tris[vertex / 3u];
  let corner = vertex % 3u;
  var p = vec2f(t.ax, t.ay);
  if (corner == 1u) { p = vec2f(t.bx, t.by); }
  if (corner == 2u) { p = vec2f(t.cx, t.cy); }
  if (corner == 0u && uniforms.style.y > 0.0) {
    p = mix(p, vec2f(t.bx + t.cx, t.by + t.cy) * 0.5, uniforms.style.y);
  }
  let local = (p + uniforms.camera.xy - uniforms.view.xy * 0.5) * uniforms.transform.z;
  let rotated = vec2f(
    local.x * uniforms.transform.x - local.y * uniforms.transform.y,
    local.x * uniforms.transform.y + local.y * uniforms.transform.x
  );
  let screen = rotated + uniforms.view.xy * 0.5;
  var out: VertexOut;
  out.position = vec4f(
    screen.x / uniforms.view.x * 2.0 - 1.0,
    1.0 - screen.y / uniforms.view.y * 2.0,
    0.0,
    1.0
  );
  out.bary = vec3f(f32(corner == 0u), f32(corner == 1u), f32(corner == 2u));
  out.kind = t.kind;
  return out;
}
@fragment fn fragmentMain(input: VertexOut) -> @location(0) vec4f {
  let edge = min(
    input.bary.y / max(fwidth(input.bary.y), 0.00001),
    input.bary.z / max(fwidth(input.bary.z), 0.00001),
  );
  if (uniforms.style.x > 0.0 && edge < uniforms.style.z) {
    if (uniforms.grout.w == 0.0) {
      return vec4f(0.25, 0.29, 0.38, 1.0);
    }
    return uniforms.grout;
  }
  if (input.kind == 0u) {
    return uniforms.colors0;
  }
  return uniforms.colors1;
}
`;

async function pipelinesFor(
  device: GPUDevice,
  format: GPUTextureFormat,
): Promise<Awaited<ReturnType<typeof createPipelines>>> {
  const existing = computePipelines.get(device);
  if (existing) return existing;
  const created = createPipelines(device, format).catch((error) => {
    computePipelines.delete(device);
    throw error;
  });
  computePipelines.set(device, created);
  return created;
}

async function createPipelines(device: GPUDevice, format: GPUTextureFormat) {
  const computeModule = device.createShaderModule({ code: COMPUTE_SHADER });
  const finalizeModule = device.createShaderModule({ code: FINALIZE_SHADER });
  const dispatchModule = device.createShaderModule({ code: DISPATCH_SHADER });
  const drawModule = device.createShaderModule({ code: DRAW_SHADER });
  const modules = [
    computeModule, finalizeModule, dispatchModule, drawModule,
  ];
  for (const module of modules) {
    const messages = await module.getCompilationInfo();
    const errors = messages.messages.filter((message) => message.type === 'error');
    if (errors.length) {
      throw new Error(errors.map((message) => message.message).join('\n'));
    }
  }
  const compute = await device.createComputePipelineAsync({
    layout: 'auto',
    compute: { module: computeModule, entryPoint: 'main' },
  });
  const finalize = await device.createComputePipelineAsync({
    layout: 'auto',
    compute: { module: finalizeModule, entryPoint: 'main' },
  });
  const dispatch = await device.createComputePipelineAsync({
    layout: 'auto',
    compute: { module: dispatchModule, entryPoint: 'main' },
  });
  const draw = await device.createRenderPipelineAsync({
    layout: 'auto',
    vertex: { module: drawModule, entryPoint: 'vertexMain' },
    fragment: { module: drawModule, entryPoint: 'fragmentMain', targets: [{ format }] },
    primitive: { topology: 'triangle-list' },
  });
  return { compute, finalize, dispatch, draw, format };
}

function paramsBuffer(
  device: GPUDevice,
  bounds: Bounds,
  variant: 'P2' | 'P3',
  origin: { x: number; y: number },
): GPUBuffer {
  const buffer = device.createBuffer({
    size: 32,
    usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST,
  });
  const data = new ArrayBuffer(32);
  const view = new DataView(data);
  view.setUint32(0, variant === 'P3' ? 0 : 1, true);
  view.setUint32(4, MAX_WAVE_TRIANGLES, true);
  view.setFloat32(8, 1 / ((1 + Math.sqrt(5)) / 2), true);
  view.setFloat32(16, bounds.minX - origin.x, true);
  view.setFloat32(20, bounds.minY - origin.y, true);
  view.setFloat32(24, bounds.maxX - origin.x, true);
  view.setFloat32(28, bounds.maxY - origin.y, true);
  device.queue.writeBuffer(buffer, 0, data);
  return buffer;
}

export async function runPenroseCompute(
  plan: PenroseSubdivisionPlan,
  variant: 'P2' | 'P3',
  canvas: HTMLCanvasElement,
  allowFallbackAdapter = true,
  verifyCount = true,
): Promise<PenroseComputeResult> {
  const setupStart = performance.now();
  const { adapter, device } = await computeDevice();
  if (!allowFallbackAdapter && adapter.info.isFallbackAdapter) {
    throw new Error('WebGPU selected a software adapter; using the CPU Penrose generator.');
  }
  const format = navigator.gpu.getPreferredCanvasFormat();
  const origin = {
    x: (plan.paddedBounds.minX + plan.paddedBounds.maxX) / 2,
    y: (plan.paddedBounds.minY + plan.paddedBounds.maxY) / 2,
  };
  const context = canvas.getContext('webgpu');
  if (!context) throw new Error('Unable to create the compute experiment canvas.');
  context.configure({ device, format, alphaMode: 'opaque' });
  const params = paramsBuffer(device, plan.paddedBounds, variant, origin);
  const counts = [0, 1].map(() => device.createBuffer({
    size: 4,
    usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST,
  }));
  const tris = [0, 1].map(() => device.createBuffer({
    size: MAX_WAVE_TRIANGLES * TRI_BYTES,
    usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST | GPUBufferUsage.VERTEX,
  }));
  const dispatchArgs = [0, 1].map(() => device.createBuffer({
    size: 12,
    usage: GPUBufferUsage.STORAGE | GPUBufferUsage.INDIRECT | GPUBufferUsage.COPY_DST,
  }));
  const indirect = device.createBuffer({
    size: 16,
    usage: GPUBufferUsage.STORAGE | GPUBufferUsage.INDIRECT | GPUBufferUsage.COPY_DST,
  });
  const countReadback = device.createBuffer({
    size: 4,
    usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ,
  });

  const pipelineStart = performance.now();
  const {
    compute: computePipeline,
    finalize: finalizePipeline,
    dispatch: dispatchPipeline,
    draw: drawPipeline,
  } = await pipelinesFor(device, format);
  const pipelineMs = performance.now() - pipelineStart;
  const drawUniforms = device.createBuffer({
    size: 112,
    usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST,
  });
  const timestampQuerySupported =
    !adapter.info.isFallbackAdapter && adapter.features.has('timestamp-query');
  const timestampCount = plan.steps * 4;
  const timestampQuerySet = timestampQuerySupported
    ? device.createQuerySet({ type: 'timestamp', count: timestampCount })
    : null;
  const timestampResolve = timestampQuerySet
    ? device.createBuffer({
        size: timestampCount * 8,
        usage: GPUBufferUsage.QUERY_RESOLVE | GPUBufferUsage.COPY_SRC,
      })
    : null;
  const timestampReadback = timestampQuerySet
    ? device.createBuffer({
        size: timestampCount * 8,
        usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ,
      })
    : null;
  const setupMs = performance.now() - setupStart;

  const uploadStart = performance.now();
  device.queue.writeBuffer(counts[0], 0, new Uint32Array([plan.initial.length]));
  device.queue.writeBuffer(tris[0], 0, packTriangles(plan.initial, origin));
  device.queue.writeBuffer(dispatchArgs[0], 0, new Uint32Array([
    Math.ceil(plan.initial.length / 64), 1, 1,
  ]));
  const uploadMs = performance.now() - uploadStart;
  const start = performance.now();
  // Every subdivision level is recorded into one command buffer: counters are
  // reset on the GPU and each level sizes the next via an indirect dispatch.
  const encoder = device.createCommandEncoder();
  let input = 0;
  for (let step = 0; step < plan.steps; step++) {
    const output = 1 - input;
    encoder.clearBuffer(counts[output]);
    const bindGroup = device.createBindGroup({
      layout: computePipeline.getBindGroupLayout(0),
      entries: [
        { binding: 0, resource: { buffer: params } },
        { binding: 1, resource: { buffer: counts[input] } },
        { binding: 2, resource: { buffer: tris[input] } },
        { binding: 3, resource: { buffer: counts[output] } },
        { binding: 4, resource: { buffer: tris[output] } },
      ],
    });
    const pass = encoder.beginComputePass(timestampQuerySet ? {
      timestampWrites: {
        querySet: timestampQuerySet,
        beginningOfPassWriteIndex: step * 4,
        endOfPassWriteIndex: step * 4 + 1,
      },
    } : undefined);
    pass.setPipeline(computePipeline);
    pass.setBindGroup(0, bindGroup);
    pass.dispatchWorkgroupsIndirect(dispatchArgs[input], 0);
    pass.end();
    const dispatchBindGroup = device.createBindGroup({
      layout: dispatchPipeline.getBindGroupLayout(0),
      entries: [
        { binding: 0, resource: { buffer: counts[output] } },
        { binding: 1, resource: { buffer: dispatchArgs[output] } },
      ],
    });
    const dispatchPass = encoder.beginComputePass(timestampQuerySet ? {
      timestampWrites: {
        querySet: timestampQuerySet,
        beginningOfPassWriteIndex: step * 4 + 2,
        endOfPassWriteIndex: step * 4 + 3,
      },
    } : undefined);
    dispatchPass.setPipeline(dispatchPipeline);
    dispatchPass.setBindGroup(0, dispatchBindGroup);
    dispatchPass.dispatchWorkgroups(1);
    dispatchPass.end();
    input = output;
  }
  const finalCount = counts[input];
  const finalTris = tris[input];
  appendFinalize(encoder, device, finalizePipeline, finalCount, indirect);
  device.queue.submit([encoder.finish()]);
  const waitStart = performance.now();
  await device.queue.onSubmittedWorkDone();
  const waitMs = performance.now() - waitStart;
  let count = 0;
  let readbackMs = 0;
  if (verifyCount) {
    const readbackStart = performance.now();
    const copyEncoder = device.createCommandEncoder();
    copyEncoder.copyBufferToBuffer(finalCount, 0, countReadback, 0, 4);
    device.queue.submit([copyEncoder.finish()]);
    try {
      await countReadback.mapAsync(GPUMapMode.READ);
    } catch (error) {
      throw new Error(`Compute count readback failed: ${error instanceof Error ? error.message : String(error)}`);
    }
    count = Math.min(
      MAX_WAVE_TRIANGLES,
      new Uint32Array(countReadback.getMappedRange().slice(0))[0],
    );
    countReadback.unmap();
    readbackMs = performance.now() - readbackStart;
  }
  let timestampTicks: bigint | null = null;
  if (verifyCount && timestampQuerySet && timestampResolve && timestampReadback) {
    const resolveEncoder = device.createCommandEncoder();
    resolveEncoder.resolveQuerySet(
      timestampQuerySet, 0, timestampCount, timestampResolve, 0,
    );
    resolveEncoder.copyBufferToBuffer(
      timestampResolve, 0, timestampReadback, 0, timestampCount * 8,
    );
    device.queue.submit([resolveEncoder.finish()]);
    await timestampReadback.mapAsync(GPUMapMode.READ);
    const timestamps = new BigUint64Array(timestampReadback.getMappedRange().slice(0));
    timestampTicks = BigInt(0);
    for (let step = 0; step < plan.steps; step++) {
      timestampTicks += timestamps[step * 4 + 1] - timestamps[step * 4];
      timestampTicks += timestamps[step * 4 + 3] - timestamps[step * 4 + 2];
    }
    timestampReadback.unmap();
  }
  const computeMs = performance.now() - start;

  const drawBindGroup = device.createBindGroup({
    layout: drawPipeline.getBindGroupLayout(0),
    entries: [
      { binding: 0, resource: { buffer: finalTris } },
      { binding: 1, resource: { buffer: drawUniforms } },
    ],
  });
  const validationTexture = device.createTexture({
    size: { width: canvas.width, height: canvas.height },
    format,
    usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC,
  });
  let destroyed = false;
  const destroyResources = () => {
    if (destroyed) return;
    destroyed = true;
    params.destroy();
    counts.forEach((buffer) => buffer.destroy());
    tris.forEach((buffer) => buffer.destroy());
    indirect.destroy();
    dispatchArgs.forEach((buffer) => buffer.destroy());
    countReadback.destroy();
    drawUniforms.destroy();
    validationTexture.destroy();
    timestampQuerySet?.destroy();
    timestampResolve?.destroy();
    timestampReadback?.destroy();
  };

  return {
    halfTileCount: count,
    computeMs,
    setupMs,
    pipelineMs,
    uploadMs,
    waitMs,
    readbackMs,
    timestampQuerySupported,
    timestampTicks,
    limits: {
      maxStorageBufferBindingSize: device.limits.maxStorageBufferBindingSize,
      maxBufferSize: device.limits.maxBufferSize,
      maxComputeWorkgroupsPerDimension: device.limits.maxComputeWorkgroupsPerDimension,
    },
    capacity: MAX_WAVE_TRIANGLES,
    async drawBenchmark({ width, height, panX, panY, zoom, rotation }) {
      const submissionStart = performance.now();
      const theta = rotation * Math.PI / 180;
      device.queue.writeBuffer(drawUniforms, 0, new Float32Array([
        width, height, 0, 0,
        panX + origin.x, panY + origin.y, 0, 0,
        Math.cos(theta), Math.sin(theta), zoom, 0,
        1, 0, 1, 0,
        249 / 255, 250 / 255, 251 / 255, 1,
        0.73, 0.86, 0.98, 1,
        0.89, 0.76, 0.98, 1,
      ]));
      const encoder = device.createCommandEncoder();
      const currentTexture = validationTexture;
      const attachments: GPURenderPassColorAttachment[] = [{
        view: currentTexture.createView(),
        clearValue: { r: 249 / 255, g: 250 / 255, b: 251 / 255, a: 1 },
        loadOp: 'clear',
        storeOp: 'store',
      }];
      const pass = encoder.beginRenderPass({ colorAttachments: attachments });
      pass.setPipeline(drawPipeline);
      pass.setBindGroup(0, drawBindGroup);
      pass.drawIndirect(indirect, 0);
      pass.end();
      const sampleWidth = 64;
      const sampleHeight = 64;
      const bytesPerRow = 256;
      const sampleBuffer = device.createBuffer({
        size: bytesPerRow * sampleHeight,
        usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ,
      });
      encoder.copyTextureToBuffer(
        {
          texture: currentTexture,
          origin: {
            x: Math.max(0, Math.floor(width / 2 - sampleWidth / 2)),
            y: Math.max(0, Math.floor(height / 2 - sampleHeight / 2)),
          },
        },
        { buffer: sampleBuffer, bytesPerRow },
        { width: sampleWidth, height: sampleHeight },
      );
      device.queue.submit([encoder.finish()]);
      const submissionMs = performance.now() - submissionStart;
      const completionStart = performance.now();
      try {
        await sampleBuffer.mapAsync(GPUMapMode.READ);
      } catch (error) {
        sampleBuffer.destroy();
        throw new Error(`Indirect draw readback failed: ${error instanceof Error ? error.message : String(error)}`);
      }

      const mapped = new Uint8Array(sampleBuffer.getMappedRange());
      let nonBackgroundPixels = 0;
      for (let y = 0; y < sampleHeight; y++) {
        for (let x = 0; x < sampleWidth; x++) {
          const offset = y * bytesPerRow + x * 4;
          const r = mapped[offset + (format === 'bgra8unorm' ? 2 : 0)];
          const g = mapped[offset + 1];
          const b = mapped[offset + (format === 'bgra8unorm' ? 0 : 2)];
          if (Math.abs(r - 249) > 8 || Math.abs(g - 250) > 8 || Math.abs(b - 251) > 8) {
            nonBackgroundPixels++;
          }
        }
      }
      sampleBuffer.unmap();
      sampleBuffer.destroy();
      return {
        submissionMs,
        completionMs: performance.now() - completionStart,
        nonBackgroundPixels,
      };
    },
    renderer: {
      draw(options: RenderOptions) {
        const theta = (options.rotation + (options.motion?.rotate ? options.motion.rotationPhase * 360 : 0)) * Math.PI / 180;
        const width = canvas.clientWidth || canvas.width;
        const height = canvas.clientHeight || canvas.height;
        const grout = hexRgb(options.renderStyle.groutColor);
        const color0 = cssColorRgb(sceneTileColor(
          options, { vertices: [], center: { x: 0, y: 0 }, colorIndex: 0 },
        ));
        const color1 = cssColorRgb(sceneTileColor(
          options, { vertices: [], center: { x: 0, y: 0 }, colorIndex: 1 },
        ));
        const grid = cssColorRgb(options.renderStyle.gridColor);
        device.queue.writeBuffer(drawUniforms, 0, new Float32Array([
          width, height, 0, 0,
          options.panX + origin.x, options.panY + origin.y, 0, 0,
          Math.cos(theta), Math.sin(theta), options.zoomLevel, 0,
          options.renderStyle.gridVisible ? 1 : 0,
          options.renderStyle.groutWidth,
          options.renderStyle.gridWidth,
          0,
          grid[0], grid[1], grid[2], 1,
          color0[0], color0[1], color0[2], 1,
          color1[0], color1[1], color1[2], 1,
        ]));
        const encoder = device.createCommandEncoder();
        const attachments: GPURenderPassColorAttachment[] = [{
          view: context.getCurrentTexture().createView(),
          clearValue: { r: grout[0], g: grout[1], b: grout[2], a: 1 },
          loadOp: 'clear',
          storeOp: 'store',
        }];
        const pass = encoder.beginRenderPass({ colorAttachments: attachments });
        pass.setPipeline(drawPipeline);
        pass.setBindGroup(0, drawBindGroup);
        pass.drawIndirect(indirect, 0);
        pass.end();
        device.queue.submit([encoder.finish()]);
      },
      updateScene: () => { throw new Error('Penrose compute scenes must be regenerated.'); },
      subscribeFailure: () => () => undefined,
      capture: async () => null,
      flush: async () => { await device.queue.onSubmittedWorkDone(); },
      destroy: destroyResources,
      failure: () => null,
    },
    destroy: destroyResources,
  };
}

function hexRgb(color: string): [number, number, number] {
  return [1, 3, 5].map((offset) => parseInt(color.slice(offset, offset + 2), 16) / 255) as [number, number, number];
}

function cssColorRgb(color: string): [number, number, number] {
  if (color.startsWith('#')) return hexRgb(color);
  const match = /^hsl\(([-.\d]+),\s*([.\d]+)%,\s*([.\d]+)%\)$/.exec(color);
  if (!match) throw new Error(`Unsupported GPU tile color: ${color}`);
  const h = ((Number(match[1]) % 360) + 360) % 360 / 360;
  const s = Number(match[2]) / 100;
  const l = Number(match[3]) / 100;
  const chroma = (1 - Math.abs(2 * l - 1)) * s;
  const x = chroma * (1 - Math.abs((h * 6) % 2 - 1));
  const m = l - chroma / 2;
  const channels = h < 1 / 6 ? [chroma, x, 0] : h < 2 / 6 ? [x, chroma, 0]
    : h < 3 / 6 ? [0, chroma, x] : h < 4 / 6 ? [0, x, chroma]
    : h < 5 / 6 ? [x, 0, chroma] : [chroma, 0, x];
  return channels.map((channel) => channel + m) as [number, number, number];
}

function appendFinalize(
  encoder: GPUCommandEncoder,
  device: GPUDevice,
  pipeline: GPUComputePipeline,
  count: GPUBuffer,
  indirect: GPUBuffer,
): void {
  const bindGroup = device.createBindGroup({
    layout: pipeline.getBindGroupLayout(0),
    entries: [
      { binding: 0, resource: { buffer: count } },
      { binding: 1, resource: { buffer: indirect } },
    ],
  });
  const pass = encoder.beginComputePass();
  pass.setPipeline(pipeline);
  pass.setBindGroup(0, bindGroup);
  pass.dispatchWorkgroups(1);
  pass.end();
}
