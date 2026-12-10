#!/usr/bin/env node
import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import { chromium } from 'playwright';
import { createServer } from 'vite';

const server = await createServer({ server: { host: '127.0.0.1', port: 0 }, logLevel: 'error' });
await server.listen();
const address = server.httpServer.address();
if (!address || typeof address === 'string') throw new Error('Vite did not provide a TCP port.');
const base = `http://127.0.0.1:${address.port}/`;
let browser;
try {
  browser = await chromium.launch({
    args: ['--enable-unsafe-swiftshader', '--enable-unsafe-webgpu', '--enable-features=Vulkan'],
  });
  for (const [variant, panX, panY, ratio, rotation, gridWidth] of [
    ['P2', 0, 0, 1, 0, 0.75], ['P3', 0, 0, 1, 0, 0.75],
    ['P2', -1000000000, -1000000000, 1, 0, 0.75], ['P3', -1000000000, -1000000000, 1, 0, 0.75],
    ['P2', 250, -300, 1.8, 37, 2], ['P3', 250, -300, 1.8, 37, 2],
  ]) {
    const images = [];
    for (const renderer of ['canvas', 'webgl2', 'webgpu']) {
      const context = await browser.newContext({ viewport: { width: 900, height: 600 }, deviceScaleFactor: ratio });
      const page = await context.newPage();
      const errors = [];
      page.on('pageerror', (error) => errors.push(error.message));
      await page.addInitScript((selection) => localStorage.setItem('tessella.renderer.v1', selection), renderer);
      if (renderer === 'webgpu') {
        await page.addInitScript(() => {
          const original = HTMLCanvasElement.prototype.getContext;
          HTMLCanvasElement.prototype.getContext = function(kind, ...args) {
            if (kind !== 'webgpu') return original.call(this, kind, ...args);
            let texture;
            return {
              configure: ({ device, format, usage }) => {
                texture?.destroy();
                texture = device.createTexture({ size: [this.width, this.height], format, usage });
              },
              getCurrentTexture: () => texture,
            };
          };
        });
      }
      const url = new URL(base);
      url.search = new URLSearchParams({
        tiling: 'penrose', penroseType: variant, iterations: '4', zoom: '0.4',
        panX: String(panX), panY: String(panY), rotation: String(rotation),
        renderStyle: JSON.stringify({ gridVisible: true, gridColor: '#000000', gridWidth, groutWidth: 0.12 }),
      }).toString();
      await page.goto(url.href);
      try {
        await page.locator(`canvas[data-composite-renderer="${renderer}"]`).waitFor({ timeout: 30000 });
      } catch (error) {
        await page.getByRole('button', { name: 'Diagnostics' }).click();
        throw new Error(`${variant} ${renderer}: ${await page.locator('body').innerText()}; page errors: ${errors.join('; ')}`, { cause: error });
      }
      const image = await page.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => {
        const pixels = canvas.getContext('2d').getImageData(0, 0, canvas.width, canvas.height);
        return { width: canvas.width, height: canvas.height, data: Array.from(pixels.data) };
      });
      assert.deepEqual(errors, [], `${variant} ${renderer}: page errors`);
      images.push(image);
      if (variant === 'P3' && panX === 0 && renderer === 'canvas') {
        await page.getByRole('button', { name: 'Export Image' }).click();
        await page.getByRole('combobox', { name: 'Export Format' }).click();
        await page.getByRole('option', { name: /SVG/ }).click();
        const svgDownload = page.waitForEvent('download');
        await page.getByRole('button', { name: 'Download' }).click();
        const svg = await readFile(await (await svgDownload).path(), 'utf8');
        assert.ok(svg.includes('<polygon') && !svg.includes('<image'), 'current SVG contains vector geometry');
        const match = await page.evaluate(async (text) => {
          const current = document.querySelector('canvas[data-active-renderer="true"]');
          const image = new Image();
          const url = URL.createObjectURL(new Blob([text], { type: 'image/svg+xml' }));
          try {
            image.src = url;
            await image.decode();
            const scratch = document.createElement('canvas');
            scratch.width = current.width;
            scratch.height = current.height;
            const ctx = scratch.getContext('2d');
            ctx.drawImage(image, 0, 0, scratch.width, scratch.height);
            const expected = current.getContext('2d').getImageData(0, 0, current.width, current.height).data;
            const actual = ctx.getImageData(0, 0, current.width, current.height).data;
            let matched = 0;
            let count = 0;
            for (let i = 0; i < expected.length; i += 4 * 31) {
              if (Math.max(...[0, 1, 2].map((c) => Math.abs(expected[i + c] - actual[i + c]))) <= 24) matched++;
              count++;
            }
            return matched / count;
          } finally {
            URL.revokeObjectURL(url);
          }
        }, svg);
        assert.ok(match > 0.9, `current SVG matches displayed frame: ${match}`);

        await page.getByRole('button', { name: 'Export Image' }).click();
        await page.getByRole('combobox', { name: 'Export Format' }).click();
        await page.getByRole('option', { name: /PNG/ }).click();
        await page.getByRole('combobox', { name: 'Export Size' }).click();
        await page.getByRole('option', { name: 'Custom Size' }).click();
        await page.getByRole('spinbutton', { name: 'Width' }).fill('300');
        await page.getByRole('spinbutton', { name: 'Height' }).fill('200');
        const pngDownload = page.waitForEvent('download');
        await page.getByRole('button', { name: 'Download' }).click();
        const png = await readFile(await (await pngDownload).path());
        assert.equal(png.readUInt32BE(16), 300);
        assert.equal(png.readUInt32BE(20), 200);
      }
      await context.close();
    }
    for (const [renderer, image] of [['WebGL', images[1]], ['WebGPU stand-in', images[2]]]) {
      assert.equal(images[0].width, image.width);
      assert.equal(images[0].height, image.height);
      let total = 0;
      let mismatch = 0;
      for (let i = 0; i < images[0].data.length; i += 4) {
        let worst = 0;
        for (let channel = 0; channel < 3; channel++) {
          const error = Math.abs(images[0].data[i + channel] - image.data[i + channel]);
          total += error;
          worst = Math.max(worst, error);
        }
        if (worst > 24) mismatch++;
      }
      const pixels = images[0].data.length / 4;
      const mean = total / (pixels * 3);
      const fraction = mismatch / pixels;
      assert.ok(mean < 1 && fraction < 0.01, `${variant} ${renderer}: mean ${mean}, mismatch ${fraction}`);
      console.log(`${variant} at ${panX},${panY}, DPR ${ratio}, rotation ${rotation}: Canvas/${renderer} mean ${mean.toFixed(3)}, mismatch ${fraction.toFixed(4)}`);
    }
  }

  const context = await browser.newContext({ viewport: { width: 900, height: 600 } });
  const page = await context.newPage();
  await page.addInitScript(() => {
    localStorage.setItem('tessella.renderer.v1', 'canvas');
    const OriginalWorker = window.Worker;
    let requests = 0;
    window.Worker = class extends OriginalWorker {
      postMessage(message, transfer) {
        requests++;
        if (requests === 1) return super.postMessage(message, transfer);
        setTimeout(() => {
          try { super.postMessage(message, transfer); } catch { /* terminated on cancellation */ }
        }, 1500);
      }
    };
  });
  await page.goto(`${base}?tiling=penrose&penroseType=P3&iterations=4&zoom=0.4`);
  const canvas = page.locator('canvas[data-composite-renderer="canvas"]');
  await canvas.waitFor({ timeout: 30000 });
  const previous = await canvas.evaluate((element) => element.toDataURL());
  await page.getByTitle('Zoom Out').click();
  await page.getByRole('button', { name: 'Cancel', exact: true }).click({ timeout: 5000 });
  assert.equal(await canvas.evaluate((element) => element.toDataURL()), previous, 'cancellation retained the completed frame');
  assert.ok(await page.getByText(/Rendering failed: Rendering cancelled/).isVisible());
  await page.getByRole('button', { name: 'Export Image' }).click();
  await page.getByRole('combobox', { name: 'Export Format' }).click();
  await page.getByRole('option', { name: /SVG/ }).click();
  const heldDownload = page.waitForEvent('download');
  await page.getByRole('button', { name: 'Download' }).click();
  const heldSvg = await readFile(await (await heldDownload).path(), 'utf8');
  assert.ok(heldSvg.includes('scale(0.4)'), 'held-frame SVG uses the displayed zoom, not the cancelled request');
  await page.getByTitle('Zoom In').click();
  await page.getByText(/Rendering failed: Rendering cancelled/).waitFor({ state: 'hidden', timeout: 30000 });
  await page.getByRole('button', { name: 'Cancel', exact: true }).waitFor({ state: 'hidden', timeout: 30000 });
  await page.getByTitle('Zoom Out').click();
  await page.getByRole('button', { name: 'Cancel', exact: true }).waitFor({ timeout: 5000 });
  await page.getByRole('button', { name: /^Pattern:/ }).click();
  await page.getByRole('button', { name: /^Square Tiling/i }).first().click();
  await page.locator('canvas[data-active-renderer="true"]:not([data-composite-renderer])').waitFor({ timeout: 30000 });
  await page.getByRole('button', { name: 'Cancel', exact: true }).waitFor({ state: 'hidden', timeout: 5000 });
  console.log('Cancellation retained the prior frame and the next request recovered.');
  console.log('Switching tilings superseded pending P2/P3 work.');
  await context.close();

  const failedContext = await browser.newContext({ viewport: { width: 900, height: 600 } });
  const failedPage = await failedContext.newPage();
  await failedPage.addInitScript(() => {
    localStorage.setItem('tessella.renderer.v1', 'canvas');
    const OriginalWorker = window.Worker;
    let requests = 0;
    window.Worker = class extends OriginalWorker {
      postMessage(message, transfer) {
        if (++requests === 2) throw new Error('Injected geometry failure');
        return super.postMessage(message, transfer);
      }
    };
  });
  await failedPage.goto(`${base}?tiling=penrose&penroseType=P2&iterations=4&zoom=0.4`);
  const failedCanvas = failedPage.locator('canvas[data-composite-renderer="canvas"]');
  await failedCanvas.waitFor({ timeout: 30000 });
  const beforeFailure = await failedCanvas.evaluate((element) => element.toDataURL());
  await failedPage.getByTitle('Zoom Out').click();
  await failedPage.getByText(/Injected geometry failure/).waitFor({ timeout: 5000 });
  assert.equal(await failedCanvas.evaluate((element) => element.toDataURL()), beforeFailure);
  await failedPage.getByTitle('Zoom In').click();
  await failedPage.getByText(/Injected geometry failure/).waitFor({ state: 'hidden', timeout: 30000 });
  console.log('Worker failure retained the prior frame and the next request recovered.');
  await failedContext.close();

  for (const variant of ['P2', 'P3']) {
    for (const renderer of ['canvas', 'webgl2']) {
      const rotationContext = await browser.newContext({ viewport: { width: 900, height: 600 } });
      const rotationPage = await rotationContext.newPage();
      await rotationPage.addInitScript((selection) => {
        localStorage.setItem('tessella.renderer.v1', selection);
        window.geometryRequests = 0;
        window.packedEdges = [];
        const OriginalWorker = window.Worker;
        window.Worker = class extends OriginalWorker {
          constructor(...args) {
            super(...args);
            this.addEventListener('message', (event) => {
              if (event.data.packed) window.packedEdges.push(event.data.packed.edgeCount);
            });
          }
          postMessage(message, transfer) {
            window.geometryRequests++;
            return super.postMessage(message, transfer);
          }
        };
      }, renderer);
      const url = new URL(base);
      url.search = new URLSearchParams({
        tiling: 'penrose', penroseType: variant, iterations: '3', zoom: '0.5',
        panX: '200', playing: 'true', motion: JSON.stringify({ rotate: true, rotationSpeed: 0.1 }),
      }).toString();
      await rotationPage.goto(url.href);
      const rotationCanvas = rotationPage.locator(`canvas[data-composite-renderer="${renderer}"]`);
      await rotationCanvas.waitFor({ timeout: 30000 });
      for (let frame = 0; frame < 3; frame++) {
        const before = await rotationCanvas.evaluate((element) => element.toDataURL());
        await rotationPage.waitForFunction((previous) => {
          const element = document.querySelector('canvas[data-composite-renderer]');
          return element && element.toDataURL() !== previous;
        }, before, { timeout: 10000 });
      }
      assert.equal(await rotationPage.evaluate(() => window.geometryRequests), 1,
        `${variant} ${renderer}: covered rotation should reuse geometry`);
      if (renderer === 'webgl2') {
        assert.deepEqual(await rotationPage.evaluate(() => window.packedEdges), [0],
          `${variant}: GPU composite should not pack unused grid edges`);
      }
      console.log(`${variant} ${renderer}: rotation produced multiple frames from one geometry request.`);
      await rotationContext.close();
    }
  }

  for (const renderer of ['canvas', 'webgl2']) {
    const measuredContext = await browser.newContext({ viewport: { width: 1100, height: 740 } });
    const measuredPage = await measuredContext.newPage();
    await measuredPage.addInitScript((selection) => localStorage.setItem('tessella.renderer.v1', selection), renderer);
    await measuredPage.goto(`${base}?tiling=penrose&penroseType=P3&iterations=7&zoom=0.37`);
    await measuredPage.locator(`canvas[data-composite-renderer="${renderer}"]`).waitFor({ timeout: 60000 });
    await measuredPage.getByRole('button', { name: 'Diagnostics' }).click();
    const diagnostics = measuredPage.getByRole('dialog', { name: 'Renderer diagnostics' });
    const value = async (label) => diagnostics.locator('dt').filter({ hasText: label }).locator('+ dd').innerText();
    const tileCount = await value(/^Tile count$/);
    const build = await value(/^Last geometry build and transfer$/);
    const frame = await value(/^Frame elapsed/);
    assert.ok(Number(tileCount.replaceAll(',', '')) > 10000, `expected dense scene, got ${tileCount}`);
    assert.match(build, /^\d+ ms$/);
    assert.match(frame, /^\d+ ms$/);
    console.log(`Dense P3 ${renderer}: ${tileCount} prepared tiles; build/transfer ${build}; frame ${frame} (one local sample).`);
    await measuredContext.close();
  }
} finally {
  await browser?.close();
  await server.close();
}
