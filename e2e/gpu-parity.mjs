#!/usr/bin/env node
/**
 * Loads the real app with Canvas and with WebGL2 and compares the visible pixels
 * (grid lines on) for several tilings and display scales. Fails on console errors.
 *
 * Usage: npm run test:gpu-parity
 * To reuse a running server: E2E_BASE_URL=http://localhost:5000/ npm run test:gpu-parity
 */
import assert from 'node:assert/strict';
import { chromium } from 'playwright';
import { createServer } from 'vite';

const TILINGS = [
  'square', 'hexagonal', 'trihexagonal', 'truncated-trihexagonal', 'snub-square', 'penrose',
];
const RATIOS = [1, 1.8];
const MAX_MEAN_ERROR = 4.5;
const MAX_MISMATCH = 0.065;

let server = null;
let base = process.env.E2E_BASE_URL;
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
    const target = new URL(base);
    const params = {
      tiling, tileSize: '40', zoom: '1',
      renderStyle: JSON.stringify({
        groutColor: '#f9fafb', groutWidth: 0, gridVisible: true, gridColor: '#000000', gridWidth: 1,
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
    await page.waitForTimeout(600);
    const pixels = await page.evaluate(() => {
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      const scratch = document.createElement('canvas');
      scratch.width = canvas.width;
      scratch.height = canvas.height;
      const ctx = scratch.getContext('2d');
      ctx.drawImage(canvas, 0, 0);
      return {
        width: canvas.width, height: canvas.height,
        data: Array.from(ctx.getImageData(0, 0, canvas.width, canvas.height).data),
      };
    });
    return { ...pixels, errors };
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
      let absolute = 0, mismatched = 0, pixels = 0;
      for (let i = 0; i < reference.data.length; i += 4) {
        let worst = 0;
        for (let c = 0; c < 3; c++) {
          const error = Math.abs(reference.data[i + c] - gpu.data[i + c]);
          absolute += error;
          worst = Math.max(worst, error);
        }
        if (worst > 24) mismatched++;
        pixels++;
      }
      const meanError = absolute / (pixels * 3);
      const mismatch = mismatched / pixels;
      const ok = meanError <= MAX_MEAN_ERROR && mismatch <= MAX_MISMATCH && errors.length === 0;
      console.log(`  ${ok ? '✓' : '✗ FAIL'} ${label}: mean error ${meanError.toFixed(2)}, `
        + `${(mismatch * 100).toFixed(1)}% pixels differ, ${errors.length} console errors`);
      if (!ok) {
        failures++;
        errors.forEach((message) => console.log(`      ${message}`));
      }
    }
  }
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
