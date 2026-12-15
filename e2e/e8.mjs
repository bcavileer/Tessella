#!/usr/bin/env node
import assert from 'node:assert/strict';
import { chromium } from 'playwright';
import { createServer } from 'vite';

const server = await createServer({
  base: '/Tessella/',
  server: { host: '127.0.0.1', port: 0 },
  logLevel: 'error',
});
let browser;
try {
  await server.listen();
  const address = server.httpServer.address();
  if (!address || typeof address === 'string') throw new Error('Vite did not provide a TCP port.');
  const base = `http://127.0.0.1:${address.port}/Tessella/`;
  browser = await chromium.launch({
    args: ['--enable-unsafe-webgpu', '--enable-unsafe-swiftshader', '--enable-features=Vulkan'],
  });
  const page = await browser.newPage({ viewport: { width: 800, height: 600 } });
  await page.addInitScript(() => {
    const original = HTMLCanvasElement.prototype.getContext;
    const contexts = new WeakMap();
    HTMLCanvasElement.prototype.getContext = function (kind, ...args) {
      if (kind !== 'webgpu') return original.call(this, kind, ...args);
      if (contexts.has(this)) return contexts.get(this);
      const canvas = this;
      const context = {
        configure({ device, format }) {
          this.device = device;
          this.format = format;
        },
        getCurrentTexture() {
          if (!this.texture || this.width !== canvas.width || this.height !== canvas.height) {
            this.texture?.destroy();
            this.width = canvas.width;
            this.height = canvas.height;
            this.texture = this.device.createTexture({
              size: [this.width, this.height], format: this.format,
              usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC,
            });
          }
          return this.texture;
        },
        unconfigure() { this.texture?.destroy(); },
      };
      contexts.set(canvas, context);
      return context;
    };
  });
  await page.goto(`${base}book-2/e8`);
  await page.getByText('240 roots · 6,720 nearest-neighbor edges').waitFor();
  assert.equal(await page.getByRole('alert').count(), 0);

  const result = await page.evaluate(async () => {
    const { initializeNativeCore } = await import('/Tessella/src/lib/native/lean-native.ts');
    const { decodeE8Graph, e8CoxeterFrame } = await import('/Tessella/src/lib/e8/e8-graph.ts');
    const { E8_SHADER } = await import('/Tessella/src/lib/e8/e8-renderer.ts');
    const { sharedWebGpuDevice } = await import('/Tessella/src/lib/gpu/webgpu-renderer.ts');
    const graph = decodeE8Graph((await initializeNativeCore()).e8Graph());
    const axes = e8CoxeterFrame(graph);
    const { device } = await sharedWebGpuDevice();
    const shader = device.createShaderModule({ code: `${E8_SHADER}
      @group(1) @binding(0) var<storage, read> rootData: array<vec4f>;
      @group(1) @binding(1) var<storage, read_write> projected: array<vec2f>;
      @compute @workgroup_size(64) fn check(@builtin(global_invocation_id) id: vec3u) {
        if (id.x < 240u) {
          projected[id.x] = project(rootData[id.x * 2u], rootData[id.x * 2u + 1u]);
        }
      }` });
    const diagnostics = await shader.getCompilationInfo();
    const errors = diagnostics.messages.filter(message => message.type === 'error');
    if (errors.length) throw new Error(errors.map(message => message.message).join('\n'));
    const pipeline = await device.createComputePipelineAsync({
      layout: 'auto', compute: { module: shader, entryPoint: 'check' },
    });
    const input = device.createBuffer({ size: graph.roots.byteLength,
      usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST });
    const uniform = device.createBuffer({ size: 96, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
    const output = device.createBuffer({ size: 240 * 8, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC });
    const readback = device.createBuffer({ size: 240 * 8, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ });
    const values = new Float32Array(24);
    values.set(axes[0], 0);
    values.set(axes[1], 8);
    device.queue.writeBuffer(input, 0, graph.roots);
    device.queue.writeBuffer(uniform, 0, values);
    const viewGroup = device.createBindGroup({ layout: pipeline.getBindGroupLayout(0),
      entries: [{ binding: 0, resource: { buffer: uniform } }] });
    const dataGroup = device.createBindGroup({ layout: pipeline.getBindGroupLayout(1),
      entries: [{ binding: 0, resource: { buffer: input } }, { binding: 1, resource: { buffer: output } }] });
    const encoder = device.createCommandEncoder();
    const pass = encoder.beginComputePass();
    pass.setPipeline(pipeline);
    pass.setBindGroup(0, viewGroup);
    pass.setBindGroup(1, dataGroup);
    pass.dispatchWorkgroups(4);
    pass.end();
    encoder.copyBufferToBuffer(output, 0, readback, 0, 240 * 8);
    device.queue.submit([encoder.finish()]);
    await readback.mapAsync(GPUMapMode.READ);
    const actual = new Float32Array(readback.getMappedRange());
    let maxError = 0;
    for (let i = 0; i < 240; i++) for (let axis = 0; axis < 2; axis++) {
      let expected = 0;
      for (let k = 0; k < 8; k++) expected += graph.roots[i * 8 + k] * axes[axis][k] / 2;
      maxError = Math.max(maxError, Math.abs(actual[i * 2 + axis] - expected));
    }
    readback.unmap();
    for (const buffer of [input, uniform, output, readback]) buffer.destroy();
    return { maxError };
  });
  assert.ok(result.maxError <= 2e-6, `GPU projection error ${result.maxError}`);
  await page.close();

  const unavailable = await browser.newPage();
  await unavailable.addInitScript(() => Object.defineProperty(navigator, 'gpu', { value: undefined }));
  await unavailable.goto(`${base}book-2/e8`);
  await unavailable.getByRole('alert').getByText(/WebGPU is unavailable/).waitFor();
  await unavailable.close();
  console.log(`E8 route, WebGPU availability and projection passed (max error ${result.maxError}).`);
} finally {
  await browser?.close();
  await server.close();
}
