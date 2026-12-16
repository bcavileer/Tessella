#!/usr/bin/env node
import { readFileSync } from 'node:fs';
import { chromium } from 'playwright';
import { createServer } from 'vite';

const server = await createServer({ server: { host: '127.0.0.1', port: 0 }, logLevel: 'error' });
await server.listen();
const address = server.httpServer.address();
if (!address || typeof address === 'string') throw new Error('Vite did not provide a TCP port.');
const url = `http://127.0.0.1:${address.port}/instruments/tiling-workbench?book=periodic`;
try {
  for (const mode of ['wasm-webgl2', 'lean-wgsl-webgpu']) {
    for (const gridVisible of [false, true]) {
      console.log(`Starting ${mode}, grid ${gridVisible} (warm-up and two measured runs)...`);
      const browser = await chromium.launch({
        headless: true,
        args: ['--enable-unsafe-webgpu', '--enable-unsafe-swiftshader', '--enable-features=Vulkan', '--js-flags=--expose-gc'],
      });
      let interval;
      try {
        const page = await browser.newPage({ viewport: { width: 1280, height: 720 } });
        await page.goto(url);
        await page.locator('canvas[data-active-renderer="true"][aria-hidden="true"]')
          .waitFor({ state: 'attached', timeout: 30000 });
        await page.waitForTimeout(500);
        const cdp = await browser.newBrowserCDPSession();
        const pids = (await cdp.send('SystemInfo.getProcessInfo')).processInfo.map((process) => process.id);
        let peakRss = 0;
        const sample = () => {
          let total = 0;
          for (const pid of pids) {
            try {
              const status = readFileSync(`/proc/${pid}/status`, 'utf8');
              total += Number(/^VmRSS:\s+(\d+)/m.exec(status)?.[1] ?? 0) * 1024;
            } catch (error) {
              if (error.code !== 'ENOENT' && error.code !== 'ESRCH') throw error;
            }
          }
          peakRss = Math.max(peakRss, total);
        };
        sample();
        const baselineRss = peakRss;
        interval = setInterval(sample, 20);
        await page.exposeFunction('benchmarkProgress', (iteration) =>
          console.log(`  ${mode}, grid ${gridVisible}: ${iteration === 0 ? 'warm-up' : `run ${iteration}`} complete`));
        const results = await page.evaluate(async ({ mode, gridVisible }) => {
          const { instantiateNativeCore } = await import('/src/lean/core.ts');
          const { wasmUrl } = await import('/src/lean/browser.ts');
          const { filterGeneratorBuffer } = await import('/src/tilings/generate/boundary.ts');
          const { sceneGeometryFromBuffer, geometryFrameBounds } = await import('/src/tilings/scene/visible-geometry.ts');
          const { packScene } = await import('/src/tilings/draw/gpu/packing.ts');
      const { createWebGl2Renderer } = await import('/src/tilings/draw/gpu/webgl.ts');
      const { createWebGpuPeriodicRenderer } = await import('/src/tilings/draw/gpu/webgpu.ts');
          const { loadPeriodicShaderAssets, hexWindowForBounds } = await import('/src/tilings/draw/gpu/periodic/wgsl.ts');
          const { INITIAL_STATE } = await import('/src/tilings/scene/state.ts');
          const bounds = { minX: -7562, minY: -10099, maxX: 19442, maxY: 9065 };
          const width = 1280, height = 720;
          const options = {
            ...INITIAL_STATE, zoomLevel: 0.1, panX: -5300, panY: 877,
            patternParams: { ...INITIAL_STATE.patternParams, hexOrientation: 'flat' },
            renderStyle: { ...INITIAL_STATE.renderStyle, gridVisible },
          };
          const request = { tiling: 'hexagonal', bounds, tileSize: 40, params: { hexOrientation: 'flat' } };
          const core = mode === 'wasm-webgl2'
            ? await instantiateNativeCore(await (await fetch(wasmUrl)).arrayBuffer(), { maxPeriodicCells: 300000 })
            : null;
          const samples = [];
          for (let iteration = 0; iteration < 3; iteration++) {
            globalThis.gc?.();
            const start = performance.now();
            let generationMs = 0, filterMs = 0, packingMs = 0, preparationMs = 0;
            let candidateTiles = 0, retainedTiles = 0, packedBytes = 0, drawnCells = null;
            let renderer, destroySurface = () => {};
            if (mode === 'wasm-webgl2') {
              let mark = performance.now();
              const raw = core.periodic(2, 1, 1, bounds.minX, bounds.minY, bounds.maxX, bounds.maxY, 40);
              generationMs = performance.now() - mark;
              for (let offset = 0; offset < raw.length; candidateTiles++) offset += 2 + raw[offset + 1] * 2;
              mark = performance.now();
              const filtered = filterGeneratorBuffer(raw, request);
              filterMs = performance.now() - mark;
              mark = performance.now();
              const scene = sceneGeometryFromBuffer(filtered, request, options);
              retainedTiles = scene.length;
              preparationMs = performance.now() - mark;
              mark = performance.now();
              const packed = packScene(scene, options);
              packingMs = performance.now() - mark;
              packedBytes = packed.vertices.byteLength + packed.edges.byteLength;
              const canvas = Object.assign(document.createElement('canvas'), { width, height });
              renderer = createWebGl2Renderer(canvas, packed, width, height);
            } else {
              const mark = performance.now();
              const assets = await loadPeriodicShaderAssets();
              const window = hexWindowForBounds(options, bounds, assets.metadata);
              if (!window) throw new Error('Benchmark window exceeds the experimental precision guard.');
              candidateTiles = window.countI * window.countJ;
              const pad = gridVisible ? options.renderStyle.gridWidth + 4 : 2;
              const visible = hexWindowForBounds(options, geometryFrameBounds(options, width, height, pad, pad), assets.metadata);
              if (!visible) throw new Error('Benchmark visible window exceeds the precision guard.');
              drawnCells = visible.countI * visible.countJ;
              preparationMs = performance.now() - mark;
              let texture;
              const canvas = {
                width, height,
                getContext: () => ({
                  configure: ({ device, format, usage }) => {
                    texture = device.createTexture({ size: [width, height], format, usage });
                  },
                  getCurrentTexture: () => texture,
                }),
              };
              destroySurface = () => texture?.destroy();
              renderer = await createWebGpuPeriodicRenderer(canvas, window, assets, width, height, [], true, true);
            }
            const drawStart = performance.now();
            renderer.draw(options);
            await renderer.flush();
            const drawAndCompletionMs = performance.now() - drawStart;
            const totalMs = performance.now() - start;
            if (iteration === 0) {
              renderer.draw(options, true);
              const pixels = await renderer.capture();
              if (!pixels) throw new Error('Benchmark capture unavailable.');
              let foreground = false;
              for (let index = 0; index < pixels.length; index += 4) {
                if (pixels[index + 3] && (pixels[index] !== 249 || pixels[index + 1] !== 250 || pixels[index + 2] !== 251)) {
                  foreground = true;
                  break;
                }
              }
              if (!foreground) throw new Error('Benchmark rendered no foreground pixels.');
            }
            renderer.destroy();
            destroySurface();
            if (candidateTiles !== 257049) throw new Error(`Unexpected candidate count: ${candidateTiles}`);
            if (iteration) samples.push({
              candidateTiles, drawnCells, retainedTiles: mode === 'wasm-webgl2' ? retainedTiles : null,
              generationMs, filterMs, preparationMs, packingMs, packedBytes, drawAndCompletionMs, totalMs,
            });
            await globalThis.benchmarkProgress(iteration);
          }
          return samples;
        }, { mode, gridVisible });
        sample();
        console.log(JSON.stringify({ mode, gridVisible, baselineRss, sampledPeakRss: peakRss,
          rssSampleIntervalMs: 20, sampledPids: pids, results }));
      } finally {
        clearInterval(interval);
        await browser.close();
      }
    }
  }
} finally {
  await server.close();
}
