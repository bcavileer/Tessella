#!/usr/bin/env node
import assert from 'node:assert/strict';
import { chromium } from 'playwright';
import { createServer } from 'vite';

const server = await createServer({
  server: { host: '127.0.0.1', port: 0 }, logLevel: 'error',
});
let browser;
try {
  await server.listen();
  const address = server.httpServer.address();
  if (!address || typeof address === 'string') throw new Error('Vite did not provide a TCP port.');
  browser = await chromium.launch({ args: ['--enable-unsafe-swiftshader'] });
  const page = await browser.newPage();
  await page.addInitScript(() => localStorage.setItem('tessella.renderer.v1', 'canvas'));
  await page.goto(`http://127.0.0.1:${address.port}/`);
  const results = await page.evaluate(async () => {
    const { TilingRenderer, generateGeometryAsync } = await import('/src/lib/tilings/tiling-algorithms.ts');
    const { createWebGl2Renderer, packScene } = await import('/src/lib/gpu/gpu-renderer.ts');
    const { INITIAL_STATE } = await import('/src/lib/permalink.ts');
    const cases = [
      { ratio: 1, width: 0.25, rotation: 0 },
      { ratio: 1, width: 0.75, rotation: 17 },
      { ratio: 1.8, width: 0.75, rotation: 0 },
      { ratio: 1.8, width: 8, rotation: 17 },
    ];
    return Promise.all(cases.map(async ({ ratio, width, rotation }) => {
      const options = {
        ...INITIAL_STATE, rotation,
        renderStyle: { ...INITIAL_STATE.renderStyle, gridColor: '#000000', gridWidth: width },
      };
      const off = { ...options, renderStyle: { ...options.renderStyle, gridVisible: false } };
      const scene = await generateGeometryAsync('hexagonal', options, 200, 200);
      const size = 200 * ratio;
      const canvas = document.createElement('canvas');
      canvas.width = canvas.height = size;
      const ctx = canvas.getContext('2d');
      if (!ctx) throw new Error('Canvas 2D is unavailable.');
      ctx.scale(ratio, ratio);
      const cpu = new TilingRenderer(ctx, 200, 200);
      cpu.renderGeometry(scene, off);
      const cpuOff = ctx.getImageData(0, 0, size, size).data;
      cpu.renderGeometry(scene, options);
      const cpuOn = ctx.getImageData(0, 0, size, size).data;
      const gpuCanvas = document.createElement('canvas');
      gpuCanvas.width = gpuCanvas.height = size;
      const gpu = createWebGl2Renderer(gpuCanvas, packScene(scene, options), 200, 200);
      try {
        const gl = gpuCanvas.getContext('webgl2');
        if (!gl) throw new Error('WebGL2 is unavailable.');
        const pixels = () => {
          const result = new Uint8Array(size * size * 4);
          gl.readPixels(0, 0, size, size, gl.RGBA, gl.UNSIGNED_BYTE, result);
          return result;
        };
        gpu.draw(off);
        const gpuOff = pixels();
        gpu.draw(options);
        const gpuOn = pixels();
        let cpuDarkening = 0, gpuDarkening = 0, difference = 0;
        for (let i = 0; i < cpuOn.length; i += 4) {
          const pixel = i / 4;
          const gpuIndex = ((size - 1 - Math.floor(pixel / size)) * size + pixel % size) * 4;
          for (let c = 0; c < 3; c++) {
            const cpuDelta = Math.max(0, cpuOff[i + c] - cpuOn[i + c]);
            const gpuDelta = Math.max(0, gpuOff[gpuIndex + c] - gpuOn[gpuIndex + c]);
            cpuDarkening += cpuDelta;
            gpuDarkening += gpuDelta;
            difference += Math.abs(cpuDelta - gpuDelta);
          }
        }
        return { ratio, width, rotation, cpuDarkening, gpuDarkening, difference };
      } finally {
        gpu.destroy();
      }
    }));
  });
  for (const result of results) {
    const ratio = result.gpuDarkening / result.cpuDarkening;
    const difference = result.difference / result.cpuDarkening;
    assert.ok(result.cpuDarkening > 0 && ratio >= 0.85 && ratio <= 1.2 && difference < 0.35,
      `Grid differs from Canvas: ${JSON.stringify({ ...result, ratio, difference })}`);
    console.log(`Grid ${result.width}px, DPR ${result.ratio}, rotation ${result.rotation}°: `
      + `coverage ${(ratio * 100).toFixed(1)}%, pixel difference ${(difference * 100).toFixed(1)}%`);
  }
} finally {
  await browser?.close();
  await server.close();
}
