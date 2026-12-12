#!/usr/bin/env node
import assert from 'node:assert/strict';
import { chromium } from 'playwright';
import { createServer } from 'vite';

const server = await createServer({ server: { host: '127.0.0.1', port: 0 }, logLevel: 'error' });
let browser;
try {
  await server.listen();
  const address = server.httpServer.address();
  if (!address || typeof address === 'string') throw new Error('Vite did not provide a TCP port.');
  browser = await chromium.launch({
    args: ['--enable-unsafe-webgpu', '--enable-unsafe-swiftshader', '--enable-features=Vulkan'],
  });
  const page = await browser.newPage({ viewport: { width: 360, height: 240 } });
  page.on('console', (message) => { if (message.type() === 'error') console.error(message.text()); });
  await page.goto(`http://127.0.0.1:${address.port}/`);
  const results = await page.evaluate(async () => {
    const { initializeNativeCore, NativeGeneratorLimitError } = await import('/src/lib/lean-native.ts');
    const { generateFlatGeometryAsync } = await import('/src/lib/tiling-algorithms.ts');
    const { packScene, createWebGpuRenderer, createWebGpuPeriodicRenderer } = await import('/src/lib/gpu-renderer.ts');
    const { loadPeriodicShaderAssets, hexWindow } = await import('/src/lib/periodic-wgsl.ts');
    const { INITIAL_STATE } = await import('/src/lib/permalink.ts');
    const { geometryVisibleBounds } = await import('/src/lib/tiling-algorithms.ts');
    const { hexWindowForBounds } = await import('/src/lib/periodic-wgsl.ts');
    await initializeNativeCore();
    const assets = await loadPeriodicShaderAssets();
    const rotated = {
      ...INITIAL_STATE, zoomLevel: 0.1, rotation: 30,
      patternParams: { ...INITIAL_STATE.patternParams, hexOrientation: 'flat' },
    };
    const coverage = geometryVisibleBounds('hexagonal', rotated, 1215, 807, 1215 * 0.75, 807 * 0.75);
    const padded = hexWindowForBounds(rotated, coverage, assets.metadata, Number.MAX_SAFE_INTEGER);
    if (!padded || padded.countI * padded.countJ <= 500000 ||
        !hexWindow(rotated, 1215, 807, assets.metadata)) {
      throw new Error('Rotated WGSL coverage should not be limited by the Wasm CPU cell cap.');
    }
    const dense = { ...rotated, tileSize: 14 };
    const denseBounds = geometryVisibleBounds('hexagonal', dense, 1215, 807, 4.75, 4.75);
    const denseWindow = hexWindowForBounds(dense, denseBounds, assets.metadata);
    if (!denseWindow || denseWindow.countI * denseWindow.countJ <= 500000 ||
        !hexWindow(dense, 1215, 807, assets.metadata)) {
      throw new Error('A supported WGSL draw above the CPU cap was rejected.');
    }
    let cpuRefused = false;
    try {
      await generateFlatGeometryAsync('hexagonal', dense, 1215, 807, 4.75, 4.75);
    } catch (error) {
      if (!(error instanceof NativeGeneratorLimitError)) throw error;
      cpuRefused = true;
    }
    if (!cpuRefused) throw new Error('The dense reference request should exceed the CPU limit.');
    const width = 360, height = 240;
    function surface() {
      let texture;
      return {
        canvas: {
          width, height,
          getContext: () => ({
            configure: ({ device, format, usage }) => {
              texture?.destroy();
              texture = device.createTexture({ size: [width, height], format, usage });
            },
            getCurrentTexture: () => texture,
          }),
        },
        destroy: () => texture?.destroy(),
      };
    }
    const results = [];
    for (const orientation of ['pointy', 'flat']) {
      for (const gridVisible of [false, true]) {
        for (const view of ['default', 'rotated', 'distant']) {
          const rotated = view !== 'default';
          const options = {
            ...INITIAL_STATE, tileSize: 35, zoomLevel: rotated ? 0.8 : 1,
            panX: view === 'distant' ? 100000061 : rotated ? 61 : 0,
            panY: view === 'distant' ? -100000037 : rotated ? -37 : 0,
            rotation: rotated ? 23 : 0,
            patternParams: { ...INITIAL_STATE.patternParams, hexOrientation: orientation },
            renderStyle: { ...INITIAL_STATE.renderStyle, gridVisible, groutWidth: 0.12 },
          };
          const source = await generateFlatGeometryAsync('hexagonal', options, width, height, width * 0.75, height * 0.75);
          const packed = packScene(source, options);
          const window = hexWindow(options, width, height, assets.metadata);
          if (view === 'distant' && gridVisible) {
            if (window) throw new Error('Distant grid should use the packed renderer.');
            results.push({ orientation, gridVisible, rotated, view, fallback: true });
            continue;
          }
          if (!window) throw new Error('Supported parity case was rejected.');
          const first = surface(), second = surface();
          const standard = await createWebGpuRenderer(first.canvas, packed, width, height, [], true, true);
          const direct = await createWebGpuPeriodicRenderer(second.canvas, window, assets, width, height, [], true, true);
          try {
            standard.draw(options, true);
            const reference = await standard.capture();
            direct.draw(options, true);
            const actual = await direct.capture();
            if (!reference || !actual) throw new Error('WebGPU capture failed.');
            if (!packed.triangleVertexCount) throw new Error('The reference scene has no triangles.');
            const colors = new Set();
            let absolute = 0, mismatch = 0, checksum = 0;
            for (let i = 0; i < reference.length; i += 4) {
              colors.add(`${reference[i]},${reference[i + 1]},${reference[i + 2]}`);
              checksum = (Math.imul(checksum, 31) + reference[i] + reference[i + 1] * 3 + reference[i + 2] * 7) >>> 0;
              let worst = 0;
              for (let c = 0; c < 3; c++) {
                const delta = Math.abs(reference[i + c] - actual[i + c]);
                absolute += delta;
                worst = Math.max(worst, delta);
              }
              if (worst > 24) mismatch++;
            }
            if (colors.size < 2) throw new Error('The reference capture contains no visible tile boundaries.');
            results.push({ orientation, gridVisible, rotated, view,
              mean: absolute / (width * height * 3), mismatch: mismatch / (width * height), checksum });
          } finally {
            standard.destroy();
            direct.destroy();
            first.destroy();
            second.destroy();
          }
        }
      }
    }
    return results;
  });
  for (const result of results) {
    if (result.fallback) {
      console.log(`${result.orientation}, grid true, distant: precision/edge-key fallback`);
      continue;
    }
    console.log(`${result.orientation}, grid ${result.gridVisible}, ${result.view}: `
      + `mean ${result.mean.toFixed(3)}, mismatch ${(result.mismatch * 100).toFixed(2)}%`);
    assert.ok(result.mean <= 2 && result.mismatch <= 0.03, 'Periodic WGSL parity failed');
  }
  for (const orientation of ['pointy', 'flat']) {
    const without = results.find((result) => result.orientation === orientation && !result.rotated && !result.gridVisible);
    const withGrid = results.find((result) => result.orientation === orientation && !result.rotated && result.gridVisible);
    assert.notEqual(without.checksum, withGrid.checksum, 'The grid must visibly affect the reference image');
  }
  const firstPointy = results.find((result) => result.orientation === 'pointy' && result.view === 'default' && !result.gridVisible);
  const firstFlat = results.find((result) => result.orientation === 'flat' && result.view === 'default' && !result.gridVisible);
  assert.notEqual(firstPointy.checksum, firstFlat.checksum, 'Orientations must produce different reference images');

  const generalResults = await page.evaluate(async () => {
    const { initializeNativeCore } = await import('/src/lib/lean-native.ts');
    const { generateFlatGeometryAsync } = await import('/src/lib/tiling-algorithms.ts');
    const { packScene, createWebGpuRenderer, createWebGpuGeneralPeriodicRenderer } = await import('/src/lib/gpu-renderer.ts');
    const { generalPeriodicWindow, loadGeneralPeriodicAssets } = await import('/src/lib/periodic-general-wgsl.ts');
    const { INITIAL_STATE } = await import('/src/lib/permalink.ts');
    await initializeNativeCore();
    const width = 320, height = 240;
    function surface() {
      let texture;
      return {
        canvas: {
          width, height,
          getContext: () => ({
            configure: ({ device, format, usage }) => {
              texture?.destroy();
              texture = device.createTexture({ size: [width, height], format, usage });
            },
            getCurrentTexture: () => texture,
          }),
        },
        destroy: () => texture?.destroy(),
      };
    }
    const cases = [
      ['square', {}],
      ...['equilateral', 'isosceles', 'scalene'].map((triangleType) => ['triangular', { triangleType }]),
      ...[0, 0.000000000001, 0.99e-9 * (2 + Math.sqrt(2)) / 70,
        1.01e-9 * (2 + Math.sqrt(2)) / 70, 0.2, 0.5, 1]
        .map((truncationLevel) => ['truncated-square', { truncationLevel }]),
      ['trihexagonal', {}], ['elongated-triangular', {}],
      ...['right', 'left'].map((snubChirality) => ['snub-hexagonal', { snubChirality }]),
      ['truncated-hexagonal', {}],
      ...['right', 'left'].map((snubChirality) => ['snub-square', { snubChirality }]),
      ['rhombitrihexagonal', {}],
      ['trihexagonal', {}, { rotationCenter: 'view', groutWidth: 0 }],
      ['rhombitrihexagonal', {}, { customShapeColors: true, groutWidth: 0 }],
    ];
    const results = [];
    for (const [type, params, extra = {}] of cases) {
      for (const gridVisible of [false, true]) {
        const options = {
          ...INITIAL_STATE, tileSize: 35, zoomLevel: 0.8, panX: 61, panY: -37, rotation: 23,
          rotationCenter: extra.rotationCenter ?? INITIAL_STATE.rotationCenter,
          colorScheme: extra.customShapeColors ? 'custom' : INITIAL_STATE.colorScheme,
          customPalette: extra.customShapeColors
            ? { ...INITIAL_STATE.customPalette, mapping: 'shape', colors: ['#ff3322', '#22cc44', '#3333ee'] }
            : INITIAL_STATE.customPalette,
          patternParams: { ...INITIAL_STATE.patternParams, ...params },
          renderStyle: { ...INITIAL_STATE.renderStyle, gridVisible, groutWidth: extra.groutWidth ?? 0.12 },
        };
        const assets = await loadGeneralPeriodicAssets(type, options);
        const window = generalPeriodicWindow(type, options, width, height, assets.metadata);
        if (!window) throw new Error(`${type} ${JSON.stringify(params)} was unexpectedly rejected.`);
        const source = await generateFlatGeometryAsync(type, options, width, height, width * 0.75, height * 0.75);
        const first = surface(), second = surface();
        let packed;
        try {
          packed = packScene(source, options);
        } catch (error) {
          throw new Error(`${type} ${JSON.stringify(params)} reference packing failed: ${error.message}`);
        }
        const standard = await createWebGpuRenderer(first.canvas, packed, width, height, [], true, true);
        const direct = await createWebGpuGeneralPeriodicRenderer(second.canvas, type, window, assets, width, height, [], true, true);
        try {
          standard.draw(options, true);
          const reference = await standard.capture();
          direct.draw(options, true);
          const actual = await direct.capture();
          if (!reference || !actual) throw new Error('WebGPU capture failed.');
          let absolute = 0, mismatch = 0, checksum = 0;
          const colors = new Set();
          for (let index = 0; index < reference.length; index += 4) {
            colors.add(`${reference[index]},${reference[index + 1]},${reference[index + 2]}`);
            checksum = (Math.imul(checksum, 31) + reference[index] +
              reference[index + 1] * 3 + reference[index + 2] * 7) >>> 0;
            let worst = 0;
            for (let channel = 0; channel < 3; channel++) {
              const delta = Math.abs(reference[index + channel] - actual[index + channel]);
              absolute += delta;
              worst = Math.max(worst, delta);
            }
            if (worst > 24) mismatch++;
          }
          if (colors.size < 3) throw new Error(`${type} produced a blank or monochrome reference.`);
          results.push({ type, params, gridVisible, checksum,
            mean: absolute / (width * height * 3), mismatch: mismatch / (width * height) });
        } finally {
          standard.destroy();
          direct.destroy();
          first.destroy();
          second.destroy();
        }
      }
    }
    return results;
  });
  for (const result of generalResults) {
    console.log(`${result.type} ${JSON.stringify(result.params)}, grid ${result.gridVisible}: `
      + `mean ${result.mean.toFixed(3)}, mismatch ${(result.mismatch * 100).toFixed(2)}%`);
    assert.ok(result.mean <= 2 && result.mismatch <= 0.03, 'Periodic WGSL parity failed');
  }
  for (let index = 0; index < generalResults.length; index += 2) {
    assert.notEqual(generalResults[index].checksum, generalResults[index + 1].checksum,
      `${generalResults[index].type} grid must visibly affect the reference image`);
  }

  for (const mode of ['default', 'on', 'off', 'missing', 'mismatched', 'general-missing', 'general-mismatched',
    'unsupported', 'no-dedup', 'distant-grid', 'recovery', 'general-recovery', 'no-webgpu']) {
    const testPage = await browser.newPage({ viewport: { width: 360, height: 240 } });
    await testPage.route('**/__wgsl_test**', (route) =>
      route.fulfill({ contentType: 'text/html', body: '<!doctype html>' }));
    if (mode === 'missing') {
      await testPage.route('**/lean-wgsl/hexagonal.wgsl', (route) => route.fulfill({ status: 404, body: 'missing' }));
    }
    if (mode === 'mismatched') {
      await testPage.route('**/lean-wgsl/hexagonal.json', async (route) => {
        const response = await route.fetch();
        const metadata = await response.json();
        metadata.shaderHash = (metadata.shaderHash + 1) >>> 0;
        await route.fulfill({ response, json: metadata });
      });
    }
    if (mode === 'general-missing') {
      await testPage.route('**/lean-wgsl/periodic-square.wgsl', (route) =>
        route.fulfill({ status: 404, body: 'missing' }));
    }
    if (mode === 'general-mismatched') {
      await testPage.route('**/lean-wgsl/periodic-square.json', async (route) => {
        const response = await route.fetch();
        const metadata = await response.json();
        metadata.shaderHash = (metadata.shaderHash + 1) >>> 0;
        await route.fulfill({ response, json: metadata });
      });
    }
    if (mode === 'no-webgpu') {
      await testPage.addInitScript(() => Object.defineProperty(navigator, 'gpu', { value: undefined }));
    } else {
      await testPage.addInitScript(() => {
        const requestAdapter = navigator.gpu.requestAdapter.bind(navigator.gpu);
        navigator.gpu.requestAdapter = async (...args) => {
          const adapter = await requestAdapter(...args);
          if (!adapter) return null;
          return new Proxy(adapter, {
            get(target, key) {
              if (key === 'info') return {
                vendor: target.info.vendor, architecture: target.info.architecture,
                description: target.info.description, isFallbackAdapter: false,
              };
              const value = Reflect.get(target, key, target);
              return typeof value === 'function' ? value.bind(target) : value;
            },
          });
        };
      });
    }
    try {
      const flag = mode === 'off' ? '?periodicWgsl=0' : mode === 'on' ? '?periodicWgsl=1'
        : mode === 'no-dedup' ? '?gridDedup=0' : '';
      await testPage.goto(`http://127.0.0.1:${address.port}/__wgsl_test${flag}`);
      const result = await testPage.evaluate(async (mode) => {
        const { InteractiveGpuRuntime } = await import('/src/lib/gpu-runtime.ts');
        const { INITIAL_STATE } = await import('/src/lib/permalink.ts');
        const width = 360, height = 240;
        let texture;
        const surfaces = {
          webgpu: {
            width, height,
            getContext: () => ({
              configure: ({ device, format, usage }) => {
                texture?.destroy();
                texture = device.createTexture({ size: [width, height], format, usage });
              },
              getCurrentTexture: () => texture,
            }),
          },
          webgl2: Object.assign(document.createElement('canvas'), { width, height }),
        };
        const runtime = new InteractiveGpuRuntime(mode === 'no-webgpu' ? 'auto' : 'webgpu');
        const OriginalWorker = window.Worker;
        let workerStarts = 0;
        window.Worker = class extends OriginalWorker {
          constructor(...args) {
            workerStarts++;
            super(...args);
          }
        };
        const options = mode === 'unsupported'
          ? { ...INITIAL_STATE, colorScheme: 'custom',
            customPalette: { ...INITIAL_STATE.customPalette, mapping: 'spatial' } }
          : mode === 'distant-grid' || mode === 'recovery' || mode === 'general-recovery'
            ? { ...INITIAL_STATE, panX: 100000000, panY: -100000000 }
          : INITIAL_STATE;
        try {
          const firstType = mode.startsWith('general-') ? 'square' : 'hexagonal';
          const first = await runtime.render(firstType, options, width, height, 1, surfaces);
          const moved = mode === 'default'
            ? await runtime.render('hexagonal', { ...options, panX: 20 }, width, height, 1, surfaces) : null;
          const second = mode === 'default' || mode === 'off' || mode === 'no-webgpu'
            ? await runtime.render('square', options, width, height, 1, surfaces) : null;
          const recovered = mode === 'recovery' || mode === 'general-recovery'
            ? await runtime.render(firstType, INITIAL_STATE, width, height, 1, surfaces) : null;
          const nearZeroFallback = mode === 'off'
            ? await runtime.render('truncated-square', {
              ...INITIAL_STATE, tileSize: 35, zoomLevel: 0.8, panX: 61, panY: -37, rotation: 23,
              patternParams: { ...INITIAL_STATE.patternParams,
                truncationLevel: 1.01e-9 * (2 + Math.sqrt(2)) / 70 },
            }, width, height, 1, surfaces)
            : null;
          const periodic = [];
          if (mode === 'default') {
            for (const [type, params] of [
              ['triangular', { triangleType: 'scalene' }],
              ['truncated-square', { truncationLevel: 0 }],
              ['truncated-square', { truncationLevel: 0.5 }],
              ['trihexagonal', {}], ['elongated-triangular', {}],
              ['snub-hexagonal', { snubChirality: 'left' }],
              ['truncated-hexagonal', {}], ['snub-square', { snubChirality: 'left' }],
              ['rhombitrihexagonal', {}],
            ]) {
              const settings = { ...INITIAL_STATE, patternParams: { ...INITIAL_STATE.patternParams, ...params } };
              const result = await runtime.render(type, settings, width, height, 1, surfaces);
              periodic.push({ type, detail: result.rendererDetail, tileCount: result.tileCount });
            }
          }
          return { first, moved, second, recovered, nearZeroFallback, periodic, workerStarts };
        } finally {
          window.Worker = OriginalWorker;
          runtime.destroy();
          texture?.destroy();
        }
      }, mode);
      console.log(`runtime ${mode}: ${result.first.kind}, ${result.first.rendererDetail}`);
      if (mode === 'default' || mode === 'on') {
        assert.equal(result.first.rendererDetail, 'Lean-generated periodic WGSL');
        assert.equal(result.first.tileCount, -1);
        if (mode === 'default') {
          assert.equal(result.moved.rendererDetail, 'Lean-generated periodic WGSL');
          assert.equal(result.moved.prepared, false);
          assert.equal(result.second.kind, 'webgpu', JSON.stringify(result.second));
          assert.equal(result.second.rendererDetail, 'Lean-generated periodic WGSL');
        }
        assert.equal(result.workerStarts, 0, 'Direct periodic rendering must not start a geometry worker');
        for (const item of result.periodic) {
          assert.equal(item.detail, 'Lean-generated periodic WGSL', item.type);
          assert.equal(item.tileCount, -1, item.type);
        }
      } else {
        assert.notEqual(result.first.rendererDetail, 'Lean-generated periodic WGSL');
        assert.equal(result.first.kind, mode === 'no-webgpu' ? 'webgl2' : 'webgpu');
        if (result.second) {
          assert.notEqual(result.second.rendererDetail, 'Lean-generated periodic WGSL');
          assert.equal(result.second.kind, mode === 'no-webgpu' ? 'webgl2' : 'webgpu');
        }
        if (mode === 'off') {
          assert.equal(result.nearZeroFallback.kind, 'webgpu');
          assert.ok(result.nearZeroFallback.tileCount > 0);
        }
        if (mode !== 'off') {
          assert.ok(result.first.fallback, `Expected a diagnostic for ${mode}`);
        }
        if (mode === 'recovery' || mode === 'general-recovery') {
          assert.equal(result.recovered.rendererDetail, 'Lean-generated periodic WGSL');
          assert.equal(result.recovered.fallback, null);
        }
      }
    } finally {
      await testPage.close();
    }
  }
  const exportPage = await browser.newPage({ viewport: { width: 800, height: 600 }, deviceScaleFactor: 2 });
  try {
    await exportPage.addInitScript(() => {
      localStorage.setItem('tessella.renderer.v1', 'webgl2');
      window.exportBlobs = [];
      const createObjectURL = URL.createObjectURL.bind(URL);
      URL.createObjectURL = (blob) => {
        window.exportBlobs.push(blob);
        return createObjectURL(blob);
      };
      const click = HTMLAnchorElement.prototype.click;
      HTMLAnchorElement.prototype.click = function () {
        if (!this.download) click.call(this);
      };
      const drawImage = CanvasRenderingContext2D.prototype.drawImage;
      CanvasRenderingContext2D.prototype.drawImage = function (source, ...args) {
        if (source instanceof HTMLCanvasElement &&
            source.dataset.activeRenderer === 'true' && source.getAttribute('aria-hidden') === 'true') {
          const cleared = document.createElement('canvas');
          cleared.width = source.width;
          cleared.height = source.height;
          return drawImage.call(this, cleared, ...args);
        }
        return drawImage.call(this, source, ...args);
      };
    });
    await exportPage.goto(`http://127.0.0.1:${address.port}/?hexOrientation=flat&rotation=23`);
    await exportPage.waitForFunction(() =>
      document.querySelector('canvas[data-active-renderer="true"][aria-hidden="true"]'));
    await exportPage.getByRole('button', { name: 'Export Image' }).click();
    await exportPage.getByRole('button', { name: 'Download' }).click();
    await exportPage.waitForFunction(() => window.exportBlobs.length > 0);
    const exported = await exportPage.evaluate(async () => {
      const image = await createImageBitmap(window.exportBlobs[0]);
      const current = document.querySelector('canvas[data-active-renderer="true"]');
      const canvas = document.createElement('canvas');
      canvas.width = image.width;
      canvas.height = image.height;
      const ctx = canvas.getContext('2d');
      ctx.drawImage(image, 0, 0);
      const data = ctx.getImageData(0, 0, image.width, image.height).data;
      const colors = new Set();
      let opaque = 0, total = 0;
      for (let i = 0; i < data.length; i += 388) {
        if (data[i + 3] === 255) opaque++;
        colors.add(`${data[i]},${data[i + 1]},${data[i + 2]}`);
        total++;
      }
      return { width: image.width, height: image.height, currentWidth: current.width,
        currentHeight: current.height, opaque: opaque / total, colors: colors.size };
    });
    assert.equal(exported.width, exported.currentWidth);
    assert.equal(exported.height, exported.currentHeight);
    assert.equal(exported.opaque, 1);
    assert.ok(exported.colors > 2, JSON.stringify(exported));
    console.log(`current GPU canvas export: ${exported.width}×${exported.height}, ${exported.colors} sampled colors`);
  } finally {
    await exportPage.close();
  }
} finally {
  await browser?.close();
  await server.close();
}
