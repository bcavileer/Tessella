#!/usr/bin/env node
/**
 * Compares tile fills in the real app with Canvas and WebGL2, and checks grid
 * stroke coverage separately using the same geometry in both renderers.
 *
 * Usage: npm run test:gpu-parity
 * E2E_BASE_URL must point to a Vite dev server because the grid check imports source modules.
 * Example: E2E_BASE_URL=http://localhost:5000/ npm run test:gpu-parity
 */
import assert from 'node:assert/strict';
import { chromium } from 'playwright';
import { createServer } from 'vite';

const TILINGS = ['square', 'snub-square', 'penrose'];
const RATIOS = [1, 1.8];
const MAX_MEAN_ERROR = 4.5;
const MAX_MISMATCH = 0.065;

let server = null;
let base = process.env.E2E_BASE_URL;
if (base) {
  const url = new URL(base);
  url.pathname = url.pathname.replace(/\/?$/, '/');
  base = url.href;
}
if (!base) {
  server = await createServer({ server: { host: '127.0.0.1', port: 0 }, logLevel: 'error' });
  await server.listen();
  const address = server.httpServer.address();
  if (!address || typeof address === 'string') throw new Error('Vite did not provide a TCP port.');
  base = `http://127.0.0.1:${address.port}/`;
}

async function capture(browser, ratio, tiling, renderer, rotationCenter) {
  const context = await browser.newContext({
    viewport: { width: 900, height: 600 }, deviceScaleFactor: ratio,
  });
  const page = await context.newPage();
  await page.addInitScript((selection) => localStorage.setItem('tessella.renderer.v1', selection), renderer);
  const errors = [];
  page.on('console', (message) => {
    if (message.type() === 'error') errors.push(message.text());
  });
  page.on('pageerror', (error) => errors.push(error.message));
  try {
    const target = new URL('book-1/explore', base);
    const params = {
      tiling, tileSize: '40', zoom: '1', colorScheme: 'sunset',
      renderStyle: JSON.stringify({
        groutColor: '#f9fafb', groutWidth: 0.08, gridVisible: false,
      }),
    };
    if (tiling === 'penrose') {
      params.penroseType = 'P1';
      params.iterations = '5';
    }
    target.search = new URLSearchParams(params).toString();
    if (rotationCenter) {
      target.searchParams.set('rotationCenter', rotationCenter);
      target.searchParams.set('rotation', '45');
      target.searchParams.set('panX', '120');
      target.searchParams.set('panY', '-80');
    }
    await page.goto(target.href, { waitUntil: 'domcontentloaded' });
    if (renderer === 'canvas') {
      await page.locator('canvas[data-active-renderer="true"]:not([aria-hidden="true"])').waitFor();
    } else {
      await page.locator('canvas[data-active-renderer="true"][aria-hidden="true"]')
        .waitFor({ state: 'attached', timeout: 15000 });
    }
    await page.waitForFunction(() => {
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      if (!(canvas instanceof HTMLCanvasElement) || !canvas.width || !canvas.height) return false;
      const scratch = document.createElement('canvas');
      scratch.width = canvas.width;
      scratch.height = canvas.height;
      const context = scratch.getContext('2d');
      if (!context) return false;
      context.drawImage(canvas, 0, 0);
      const { data } = context.getImageData(0, 0, canvas.width, canvas.height);
      const colors = new Set();
      let checksum = 0;
      for (let index = 0; index < data.length; index += 4 * 97) {
        colors.add(`${data[index]},${data[index + 1]},${data[index + 2]}`);
        checksum = (Math.imul(checksum, 31) + data[index] +
          data[index + 1] * 3 + data[index + 2] * 7) >>> 0;
      }
      if (colors.size < 2) return false;
      const state = window.__tessellaGpuParity ??= { checksum: null, stableFrames: 0 };
      state.stableFrames = state.checksum === checksum ? state.stableFrames + 1 : 0;
      state.checksum = checksum;
      return state.stableFrames >= 2;
    }, undefined, { timeout: 15000 });
    const pixels = await page.evaluate(() => {
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      const scratch = document.createElement('canvas');
      scratch.width = canvas.width;
      scratch.height = canvas.height;
      const ctx = scratch.getContext('2d');
      ctx.drawImage(canvas, 0, 0);
      return {
        width: canvas.width, height: canvas.height,
        rgba: new Uint8Array(ctx.getImageData(0, 0, canvas.width, canvas.height).data.buffer).toBase64(),
      };
    });
    const { width, height, rgba } = pixels;
    return { width, height, data: Buffer.from(rgba, 'base64'), errors };
  } finally {
    await context.close();
  }
}

let failures = 0;
let browser;
try {
  browser = await chromium.launch({ args: ['--enable-unsafe-swiftshader'] });
  for (const ratio of RATIOS) {
    for (const tiling of TILINGS) {
      const reference = await capture(browser, ratio, tiling, 'canvas');
      const gpu = await capture(browser, ratio, tiling, 'webgl2');
      const label = `${tiling} at ${ratio}x`;
      const errors = [...reference.errors, ...gpu.errors];
      if (reference.width !== gpu.width || reference.height !== gpu.height) {
        console.log(`  ✗ FAIL ${label}: canvas sizes differ`);
        failures++;
        continue;
      }
      let absolute = 0, mismatched = 0, interiorPixels = 0;
      const { width, height } = reference;
      const stride = width * 4;
      for (let i = 0; i < reference.data.length; i += 4) {
        let worst = 0;
        for (let c = 0; c < 3; c++) {
          const error = Math.abs(reference.data[i + c] - gpu.data[i + c]);
          absolute += error;
          worst = Math.max(worst, error);
        }
        const x = (i / 4) % width;
        const y = Math.floor(i / stride);
        if (x === 0 || x === width - 1 || y === 0 || y === height - 1) continue;
        // Canvas and WebGL sample edges differently; keep edge error in the whole-frame mean.
        const interior = [-4, 4, -stride, stride].every((offset) =>
          [0, 1, 2].every((channel) =>
            reference.data[i + channel] === reference.data[i + offset + channel],
          ),
        );
        if (!interior) continue;
        interiorPixels++;
        if (worst > 24) mismatched++;
      }
      assert.ok(interiorPixels > 0, `${label}: no flat regions to compare`);
      const meanError = absolute / (width * height * 3);
      const mismatch = mismatched / interiorPixels;
      const ok = meanError <= MAX_MEAN_ERROR && mismatch <= MAX_MISMATCH && errors.length === 0;
      console.log(`  ${ok ? '✓' : '✗ FAIL'} ${label}: mean error ${meanError.toFixed(2)}, `
        + `${(mismatch * 100).toFixed(1)}% interior pixels differ, ${errors.length} console errors`);
      if (!ok) {
        failures++;
        errors.forEach((message) => console.log(`      ${message}`));
      }
    }
  }
  const gridPage = await browser.newPage();
  await gridPage.goto(base);
  const gridResults = await gridPage.evaluate(async (baseUrl) => {
    const { TilingRenderer, generateGeometryAsync } =
      await import(new URL('src/lib/tilings/tiling-algorithms.ts', baseUrl).href);
    const { createWebGl2Renderer, packScene } =
      await import(new URL('src/lib/gpu/gpu-renderer.ts', baseUrl).href);
    const { INITIAL_STATE } = await import(new URL('src/lib/permalink.ts', baseUrl).href);
    const cases = [{ ratio: 1, width: 0.25, rotation: 0 }, { ratio: 1.8, width: 8, rotation: 17 }];
    return Promise.all(cases.map(async ({ ratio, width, rotation }) => {
      const options = {
        ...INITIAL_STATE,
        rotation,
        renderStyle: {
          ...INITIAL_STATE.renderStyle,
          gridColor: '#000000',
          gridWidth: width,
          gridVisible: true,
        },
      };
      const off = { ...options, renderStyle: { ...options.renderStyle, gridVisible: false } };
      const scene = await generateGeometryAsync('hexagonal', options, 200, 200);
      const size = 200 * ratio;
      const canvas = document.createElement('canvas');
      canvas.width = canvas.height = size;
      const context = canvas.getContext('2d');
      if (!context) throw new Error('Canvas 2D is unavailable.');
      context.scale(ratio, ratio);
      const cpu = new TilingRenderer(context, 200, 200);
      cpu.renderGeometry(scene, off);
      const cpuOff = context.getImageData(0, 0, size, size).data;
      cpu.renderGeometry(scene, options);
      const cpuOn = context.getImageData(0, 0, size, size).data;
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
          for (let channel = 0; channel < 3; channel++) {
            const cpuDelta = Math.max(0, cpuOff[i + channel] - cpuOn[i + channel]);
            const gpuDelta = Math.max(0, gpuOff[gpuIndex + channel] - gpuOn[gpuIndex + channel]);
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
  }, base);
  for (const result of gridResults) {
    const ratio = result.gpuDarkening / result.cpuDarkening;
    const difference = result.difference / result.cpuDarkening;
    assert.ok(result.cpuDarkening > 0 && ratio >= 0.85 && ratio <= 1.2 && difference < 0.35,
      `Grid differs from Canvas: ${JSON.stringify({ ...result, ratio, difference })}`);
  }
  await gridPage.close();

  for (const center of ['pattern', 'view']) {
    const reference = await capture(browser, 1, 'hexagonal', 'canvas', center);
    const gpu = await capture(browser, 1, 'hexagonal', 'webgl2', center);
    let absolute = 0;
    for (let i = 0; i < reference.data.length; i += 4) {
      for (let c = 0; c < 3; c++) absolute += Math.abs(reference.data[i + c] - gpu.data[i + c]);
    }
    const meanError = absolute / (reference.data.length / 4 * 3);
    const ok = reference.width === gpu.width && reference.height === gpu.height &&
      meanError <= MAX_MEAN_ERROR && [...reference.errors, ...gpu.errors].length === 0;
    console.log(`  ${ok ? '✓' : '✗ FAIL'} ${center} rotation center: mean error ${meanError.toFixed(2)}`);
    if (!ok) failures++;
  }
} finally {
  await browser?.close();
  await server?.close();
}
assert.equal(failures, 0, `${failures} GPU parity check(s) failed`);
console.log('All GPU parity checks passed.');
