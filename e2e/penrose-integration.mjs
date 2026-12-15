#!/usr/bin/env node
import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import { chromium } from 'playwright';
import { createServer } from 'vite';

const server = await createServer({ server: { host: '127.0.0.1', port: 0 }, logLevel: 'error' });
await server.listen();
const address = server.httpServer.address();
if (!address || typeof address === 'string') throw new Error('Vite did not provide a TCP port.');
const base = `http://127.0.0.1:${address.port}/book-1/explore`;
let browser;
try {
  browser = await chromium.launch({
    args: ['--enable-unsafe-swiftshader', '--enable-unsafe-webgpu', '--enable-features=Vulkan'],
  });
  {
    const page = await browser.newPage();
    await page.goto(base);
    const comparisons = await page.evaluate(async () => {
      const { INITIAL_STATE } = await import('/src/lib/permalink.ts');
      const { effectivePan, generateGeometryAsync, renderRotation, TilingRenderer } = await import('/src/lib/tilings/tiling-algorithms.ts');
      const results = [];
      for (const [variant, ratio, rotation, pan, gridWidth] of [
        ['P2', 1, 37, 250, 0.75], ['P3', 2, 73, -1e9, 2],
        ['P2', 0.5, 137, 123, 2], ['P3', 1, 37, 250, 2],
      ]) {
        const width = 400, height = 300, pad = 8;
        const options = {
          ...INITIAL_STATE, zoomLevel: 0.38, rotation, panX: pan, panY: -pan,
          patternParams: { ...INITIAL_STATE.patternParams, penroseType: variant, iterations: 6 },
          renderStyle: { ...INITIAL_STATE.renderStyle, gridVisible: true, gridWidth },
        };
        const scene = await generateGeometryAsync('penrose', options, width, height, pad, pad);
        const canvas = document.createElement('canvas');
        canvas.width = (width + 2 * pad) * ratio;
        canvas.height = (height + 2 * pad) * ratio;
        const ctx = canvas.getContext('2d', { willReadFrequently: true });
        const reset = () => {
          ctx.setTransform(1, 0, 0, 1, 0, 0);
          ctx.fillStyle = '#fff';
          ctx.fillRect(0, 0, canvas.width, canvas.height);
          ctx.setTransform(ratio, 0, 0, ratio, 0, 0);
        };
        reset();
        const origin = scene[0]?.tile.center ?? { x: 0, y: 0 };
        const panOffset = effectivePan(options);
        ctx.save();
        ctx.translate(pad + width / 2, pad + height / 2);
        ctx.rotate(renderRotation(options) * Math.PI / 180);
        ctx.scale(options.zoomLevel, options.zoomLevel);
        ctx.translate(panOffset.x - width / 2 + origin.x, panOffset.y - height / 2 + origin.y);
        ctx.strokeStyle = options.renderStyle.gridColor;
        ctx.lineWidth = gridWidth / options.zoomLevel;
        for (const { tile } of scene) {
          ctx.beginPath();
          ctx.moveTo(tile.vertices[0].x - origin.x, tile.vertices[0].y - origin.y);
          for (const point of tile.vertices.slice(1)) ctx.lineTo(point.x - origin.x, point.y - origin.y);
          ctx.closePath();
          ctx.stroke();
        }
        ctx.restore();
        const expected = ctx.getImageData(0, 0, canvas.width, canvas.height).data;
        let strokes = 0;
        const stroke = ctx.stroke.bind(ctx);
        ctx.stroke = (...args) => { strokes++; return stroke(...args); };
        const renderer = new TilingRenderer(ctx, width, height, pad, pad);
        for (const reused of [false, true]) {
          reset();
          strokes = 0;
          const result = await renderer.renderGeometryAsync(scene, options, () => true, true);
          const actual = ctx.getImageData(0, 0, canvas.width, canvas.height).data;
          let changed = 0, max = 0;
          for (let i = 0; i < actual.length; i += 4) {
            let worst = 0;
            for (let c = 0; c < 4; c++) worst = Math.max(worst, Math.abs(actual[i + c] - expected[i + c]));
            if (worst) changed++;
            max = Math.max(max, worst);
          }
          results.push({ variant, ratio, reused, tiles: scene.length, strokes, changed, max,
            pixels: canvas.width * canvas.height, rendered: result !== null });
        }
      }
      return results;
    });
    for (const comparison of comparisons) {
      assert.ok(comparison.rendered && comparison.tiles > 0, `grid comparison rendered: ${JSON.stringify(comparison)}`);
      // Async time-slice yields can cause small Canvas AA differences (~12–28)
      // across flushes, whereas a missing #6b7280-on-white stroke differs by ~148.
      assert.ok(comparison.max <= 32 && comparison.changed / comparison.pixels < 0.01,
        `culled grid matches reference: ${JSON.stringify(comparison)}`);
    }
    assert.ok(comparisons.some(({ strokes, tiles }) => strokes < tiles), 'grid culling skips off-screen strokes');
    await page.close();
  }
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

  {
    const images = [];
    for (const renderer of ['canvas', 'webgl2']) {
      const context = await browser.newContext({ viewport: { width: 900, height: 600 } });
      const page = await context.newPage();
      const errors = [];
      page.on('pageerror', (error) => errors.push(error.message));
      await page.addInitScript((selection) => localStorage.setItem('tessella.renderer.v1', selection), renderer);
      const url = new URL(base);
      url.search = new URLSearchParams({
        tiling: 'penrose', penroseType: 'P1', iterations: '5', zoom: '1',
        panX: '0', panY: '0', rotation: '0',
        renderStyle: JSON.stringify({ gridVisible: true, gridColor: '#000000', gridWidth: 1, groutWidth: 0.12 }),
      }).toString();
      await page.goto(url.href);
      if (renderer === 'canvas') {
        await page.locator('canvas[data-active-renderer="true"]:not([aria-hidden="true"])')
          .waitFor({ timeout: 30000 });
      } else {
        await page.locator('canvas[data-active-renderer="true"][aria-hidden="true"]')
          .waitFor({ state: 'attached', timeout: 30000 });
      }
      await page.waitForTimeout(600);
      const image = await page.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => {
        const scratch = document.createElement('canvas');
        scratch.width = canvas.width;
        scratch.height = canvas.height;
        const context = scratch.getContext('2d');
        context.drawImage(canvas, 0, 0);
        const pixels = context.getImageData(0, 0, canvas.width, canvas.height);
        return { width: canvas.width, height: canvas.height, data: Array.from(pixels.data) };
      });
      assert.deepEqual(errors, [], `P1 ${renderer}: page errors`);
      assert.ok(image.data.some((value, index) => index % 4 !== 3 && value < 240),
        `P1 ${renderer}: visible geometry`);
      images.push(image);

      if (renderer === 'canvas') {
        await page.getByRole('button', { name: 'Export Image' }).click();
        await page.getByRole('combobox', { name: 'Export Format' }).click();
        await page.getByRole('option', { name: /SVG/ }).click();
        let download = page.waitForEvent('download');
        await page.getByRole('button', { name: 'Download' }).click();
        const svg = await readFile(await (await download).path(), 'utf8');
        assert.ok(svg.includes('<polygon') && !svg.includes('<image'), 'P1 SVG contains vector geometry');

        await page.getByRole('button', { name: 'Export Image' }).click();
        await page.getByRole('combobox', { name: 'Export Format' }).click();
        await page.getByRole('option', { name: /PNG/ }).click();
        download = page.waitForEvent('download');
        await page.getByRole('button', { name: 'Download' }).click();
        const png = await readFile(await (await download).path());
        assert.equal(png.toString('hex', 0, 8), '89504e470d0a1a0a', 'P1 PNG signature');

        await page.getByRole('button', { name: 'Export Image' }).click();
        await page.getByRole('combobox', { name: 'Export Format' }).click();
        await page.getByRole('option', { name: /JPEG/ }).click();
        download = page.waitForEvent('download');
        await page.getByRole('button', { name: 'Download' }).click();
        const jpeg = await readFile(await (await download).path());
        assert.equal(jpeg[0], 0xff, 'P1 JPEG start marker');
        assert.equal(jpeg[1], 0xd8, 'P1 JPEG start marker');
      }
      await context.close();
    }
    for (const [renderer, image] of [['WebGL', images[1]]]) {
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
      assert.ok(mean <= 6 && fraction <= 0.12, `P1 Canvas/${renderer}: mean ${mean}, mismatch ${fraction}`);
      console.log(`P1 at default view: Canvas/${renderer} mean ${mean.toFixed(3)}, mismatch ${fraction.toFixed(4)}`);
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
  await page.getByRole('combobox', { name: /^Pattern:/ }).click();
  await page.getByRole('option', { name: /^Square Tiling/i }).click();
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
    const moreActions = measuredPage.getByRole('button', { name: 'More actions' });
    if (await moreActions.isVisible()) await moreActions.click();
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
