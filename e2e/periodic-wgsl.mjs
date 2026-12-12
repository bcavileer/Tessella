#!/usr/bin/env node
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdtemp, readFile, rmdir, unlink } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { chromium } from 'playwright';

const directory = await mkdtemp(path.join(tmpdir(), 'tessella-wgsl-'));
const artifact = path.join(directory, 'hexagonal.wgsl');
let browser;
try {
  execFileSync('lake', ['-d', 'proofs', 'exe', 'emit_hex_wgsl', artifact], { stdio: 'inherit' });
  const source = await readFile(artifact, 'utf8');
  browser = await chromium.launch({
    args: ['--enable-unsafe-webgpu', '--enable-unsafe-swiftshader', '--enable-features=Vulkan'],
  });
  const page = await browser.newPage();
  await page.route('http://localhost/**', (route) =>
    route.fulfill({ contentType: 'text/html', body: '<!doctype html>' }));
  await page.goto('http://localhost/');
  const results = await page.evaluate(async (generated) => {
    const adapter = await navigator.gpu?.requestAdapter();
    if (!adapter) throw new Error('WebGPU adapter unavailable');
    const device = await adapter.requestDevice();
    const shader = device.createShaderModule({ code: `${generated}
      @group(0) @binding(0) var<storage, read_write> output: array<vec2<f32>>;
      @compute @workgroup_size(1)
      fn main(@builtin(global_invocation_id) id: vec3<u32>) {
        let vertex = id.x % 6u;
        switch id.x / 6u {
          case 0u: { output[id.x] = hex_flat_vertex(0i, 0i, vertex, 1.0); }
          case 1u: { output[id.x] = hex_pointy_vertex(0i, 0i, vertex, 1.0); }
          case 2u: { output[id.x] = hex_flat_vertex(-123i, 456i, vertex, 0.5); }
          case 3u: { output[id.x] = hex_pointy_vertex(-123i, 456i, vertex, 0.5); }
          case 4u: { output[id.x] = hex_flat_vertex(1000000i, 1000000i, vertex, 0.5); }
          default: { output[id.x] = hex_pointy_vertex(-1000000i, 1000000i, vertex, 0.5); }
        }
      }` });
    const info = await shader.getCompilationInfo();
    const errors = info.messages.filter((message) => message.type === 'error');
    if (errors.length) throw new Error(errors.map((message) => message.message).join('\n'));
    const pipeline = await device.createComputePipelineAsync({
      layout: 'auto', compute: { module: shader, entryPoint: 'main' },
    });
    const size = 36 * 2 * 4;
    const output = device.createBuffer({ size, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC });
    const readback = device.createBuffer({ size, usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST });
    const bindGroup = device.createBindGroup({
      layout: pipeline.getBindGroupLayout(0), entries: [{ binding: 0, resource: { buffer: output } }],
    });
    const commands = device.createCommandEncoder();
    const pass = commands.beginComputePass();
    pass.setPipeline(pipeline);
    pass.setBindGroup(0, bindGroup);
    pass.dispatchWorkgroups(36);
    pass.end();
    commands.copyBufferToBuffer(output, 0, readback, 0, size);
    device.queue.submit([commands.finish()]);
    await readback.mapAsync(GPUMapMode.READ);
    const values = Array.from(new Float32Array(readback.getMappedRange().slice(0)));
    readback.unmap();
    output.destroy();
    readback.destroy();
    device.destroy();
    return values;
  }, source);

  const vertices = [[2, 0], [1, 1], [-1, 1], [-2, 0], [-1, -1], [1, -1]];
  const cases = [
    [0, 0, 1, false], [0, 0, 1, true], [-123, 456, 0.5, false], [-123, 456, 0.5, true],
    [1000000, 1000000, 0.5, false], [-1000000, 1000000, 0.5, true],
  ];
  for (const [caseIndex, [i, j, halfSize, pointy]] of cases.entries()) {
    for (const [vertexIndex, [x, y]] of vertices.entries()) {
      const expectedX = halfSize * (3 * i + 3 * j + x);
      const expectedY = halfSize * (i - j + y) * Math.sqrt(3);
      const expected = pointy ? [-expectedY, expectedX] : [expectedX, expectedY];
      for (let axis = 0; axis < 2; axis++) {
        const actual = results[(caseIndex * 6 + vertexIndex) * 2 + axis];
        assert.ok(Math.abs(actual - expected[axis]) <= Math.max(0.0001, Math.abs(expected[axis]) * 1e-7),
          `case ${caseIndex}, vertex ${vertexIndex}, axis ${axis}: ${actual} != ${expected[axis]}`);
      }
    }
  }
  console.log('Lean-emitted hexagonal WGSL compiled and 36 vertex positions matched.');
} finally {
  await browser?.close();
  await unlink(artifact).catch((error) => { if (error.code !== 'ENOENT') throw error; });
  await unlink(path.join(directory, 'hexagonal.json')).catch((error) => { if (error.code !== 'ENOENT') throw error; });
  await rmdir(directory);
}
