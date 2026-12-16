import { expect, test } from '@playwright/test';
import { installWebGpuStandInContext } from '../fixtures/canvas-helpers';
import { startSubpathViteServer } from '../fixtures/subpath-server';

test.describe('E8 explorer WebGPU route and projection', { tag: ['@gpu'] }, () => {
  let subpathBase = '';
  let closeServer: (() => Promise<void>) | null = null;

  test.beforeAll(async () => {
    const server = await startSubpathViteServer('/Tessella/');
    subpathBase = server.baseUrl;
    closeServer = server.close;
  });

  test.afterAll(async () => {
    await closeServer?.();
  });

  test('loads under /Tessella/ subpath and matches CPU Coxeter projection on all 240 roots', async ({
    page,
  }) => {
    await page.setViewportSize({ width: 800, height: 600 });
    await installWebGpuStandInContext(page);

    await page.goto(`${subpathBase}books/e8/instruments/explorer`);
    await expect(page.getByText('240 roots · 6,720 nearest-neighbor edges')).toBeVisible();
    await expect(page.getByRole('alert')).toHaveCount(0);

    const { maxError } = await page.evaluate(async () => {
      const load = (specifier: string) => import(/* @vite-ignore */ specifier);
      const { initializeNativeCore } = await load('/Tessella/src/lean/core.ts');
      const { decodeE8Graph, e8CoxeterFrame } = await load('/Tessella/src/content/higher-dimensions/e8/explorer/graph.ts');
      const { E8_SHADER } = await load('/Tessella/src/content/higher-dimensions/e8/explorer/renderer.ts');
      const { sharedWebGpuDevice } = await load('/Tessella/src/gpu/device.ts');

      const graph = decodeE8Graph((await initializeNativeCore()).e8Graph());
      const axes = e8CoxeterFrame(graph);
      const { device } = await sharedWebGpuDevice();
      const shader = device.createShaderModule({
        code: `${E8_SHADER}
          @group(1) @binding(0) var<storage, read> rootData: array<vec4f>;
          @group(1) @binding(1) var<storage, read_write> projected: array<vec2f>;
          @compute @workgroup_size(64) fn check(@builtin(global_invocation_id) id: vec3u) {
            if (id.x < 240u) {
              projected[id.x] = project(rootData[id.x * 2u], rootData[id.x * 2u + 1u]);
            }
          }`,
      });
      const diagnostics = await shader.getCompilationInfo();
      const errors = diagnostics.messages.filter((message: GPUCompilationMessage) => message.type === 'error');
      if (errors.length) {
        throw new Error(errors.map((message: GPUCompilationMessage) => message.message).join('\n'));
      }

      const pipeline = await device.createComputePipelineAsync({
        layout: 'auto',
        compute: { module: shader, entryPoint: 'check' },
      });
      const input = device.createBuffer({
        size: graph.roots.byteLength,
        usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST,
      });
      const uniform = device.createBuffer({
        size: 96,
        usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST,
      });
      const output = device.createBuffer({
        size: 240 * 8,
        usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC,
      });
      const readback = device.createBuffer({
        size: 240 * 8,
        usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ,
      });
      const values = new Float32Array(24);
      values.set(axes[0], 0);
      values.set(axes[1], 8);
      device.queue.writeBuffer(input, 0, graph.roots);
      device.queue.writeBuffer(uniform, 0, values);

      const viewGroup = device.createBindGroup({
        layout: pipeline.getBindGroupLayout(0),
        entries: [{ binding: 0, resource: { buffer: uniform } }],
      });
      const dataGroup = device.createBindGroup({
        layout: pipeline.getBindGroupLayout(1),
        entries: [
          { binding: 0, resource: { buffer: input } },
          { binding: 1, resource: { buffer: output } },
        ],
      });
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
      let worst = 0;
      for (let i = 0; i < 240; i++) {
        for (let axis = 0; axis < 2; axis++) {
          let expected = 0;
          for (let k = 0; k < 8; k++) expected += (graph.roots[i * 8 + k] * axes[axis][k]) / 2;
          worst = Math.max(worst, Math.abs(actual[i * 2 + axis] - expected));
        }
      }
      readback.unmap();
      for (const buffer of [input, uniform, output, readback]) buffer.destroy();
      return { maxError: worst };
    });

    expect(maxError).toBeLessThanOrEqual(2e-6);
  });

  test('shows a clear alert when WebGPU is unavailable', async ({ page }) => {
    await page.addInitScript(() => {
      Object.defineProperty(navigator, 'gpu', { value: undefined });
    });
    await page.goto(`${subpathBase}books/e8/instruments/explorer`);
    await expect(page.getByRole('alert')).toContainText(/WebGPU is unavailable/);
  });
});
