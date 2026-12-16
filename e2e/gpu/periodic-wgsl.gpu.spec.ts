import { expect, test } from '@playwright/test';

test.describe('Lean-generated periodic WGSL parity and runtime selection', { tag: ['@gpu', '@wgsl'] }, () => {
  test('hexagonal WGSL matches packed WebGPU reference across orientations, grids, and dense coverage above CPU cap', async ({
    page,
  }) => {
    await page.setViewportSize({ width: 360, height: 240 });
    await page.goto('/instruments/tiling-workbench?book=periodic');

    const results = await page.evaluate(async () => {
      const load = (specifier: string) => import(/* @vite-ignore */ specifier);
      const { initializeNativeCore, NativeGeneratorLimitError } = await load('/src/lean/core.ts');
      const { generateFlatGeometryAsync, geometryVisibleBounds } = await load('/src/tilings/scene/visible-geometry.ts');
      const { packScene } = await load('/src/tilings/draw/gpu/packing.ts');
      const { createWebGpuRenderer, createWebGpuPeriodicRenderer } = await load('/src/tilings/draw/gpu/webgpu.ts');
      const { loadPeriodicShaderAssets, hexWindow, hexWindowForBounds } = await load('/src/tilings/draw/gpu/periodic/wgsl.ts');
      const { INITIAL_STATE } = await load('/src/tilings/scene/state.ts');

      await initializeNativeCore();
      const assets = await loadPeriodicShaderAssets();
      const rotated = {
        ...INITIAL_STATE,
        zoomLevel: 0.1,
        rotation: 30,
        patternParams: { ...INITIAL_STATE.patternParams, hexOrientation: 'flat' },
      };
      const coverage = geometryVisibleBounds('hexagonal', rotated, 1215, 807, 1215 * 0.75, 807 * 0.75);
      const padded = hexWindowForBounds(rotated, coverage, assets.metadata, Number.MAX_SAFE_INTEGER);
      if (!padded || padded.countI * padded.countJ <= 500000 || !hexWindow(rotated, 1215, 807, assets.metadata)) {
        throw new Error('Rotated WGSL coverage should not be limited by the Wasm CPU cell cap.');
      }

      const dense = { ...rotated, tileSize: 14 };
      const denseBounds = geometryVisibleBounds('hexagonal', dense, 1215, 807, 4.75, 4.75);
      const denseWindow = hexWindowForBounds(dense, denseBounds, assets.metadata);
      if (!denseWindow || denseWindow.countI * denseWindow.countJ <= 500000 || !hexWindow(dense, 1215, 807, assets.metadata)) {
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

      const width = 360;
      const height = 240;
      function surface() {
        let texture: GPUTexture | undefined;
        return {
          canvas: {
            width,
            height,
            getContext: () => ({
              configure: ({ device, format, usage }: { device: GPUDevice; format: GPUTextureFormat; usage: GPUTextureUsageFlags }) => {
                texture?.destroy();
                texture = device.createTexture({ size: [width, height], format, usage });
              },
              getCurrentTexture: () => texture,
            }),
          },
          destroy: () => texture?.destroy(),
        };
      }

      const out: Array<{
        orientation: string;
        gridVisible: boolean;
        rotated: boolean;
        view: string;
        fallback?: boolean;
        mean?: number;
        mismatch?: number;
        checksum?: number;
      }> = [];

      for (const orientation of ['pointy', 'flat']) {
        for (const gridVisible of [false, true]) {
          for (const view of ['rotated', 'distant']) {
            const isRotated = view !== 'default';
            const options = {
              ...INITIAL_STATE,
              tileSize: 35,
              zoomLevel: isRotated ? 0.8 : 1,
              panX: view === 'distant' ? 100000061 : isRotated ? 61 : 0,
              panY: view === 'distant' ? -100000037 : isRotated ? -37 : 0,
              rotation: isRotated ? 23 : 0,
              patternParams: { ...INITIAL_STATE.patternParams, hexOrientation: orientation },
              renderStyle: { ...INITIAL_STATE.renderStyle, gridVisible, groutWidth: 0.12 },
            };
            const source = await generateFlatGeometryAsync('hexagonal', options, width, height, width * 0.75, height * 0.75);
            const packed = packScene(source, options);
            const win = hexWindow(options, width, height, assets.metadata);
            if (view === 'distant' && gridVisible) {
              if (win) throw new Error('Distant grid should use the packed renderer.');
              out.push({ orientation, gridVisible, rotated: isRotated, view, fallback: true });
              continue;
            }
            if (!win) throw new Error('Supported parity case was rejected.');
            const first = surface();
            const second = surface();
            const standard = await createWebGpuRenderer(first.canvas, packed, width, height, [], true, true);
            const direct = await createWebGpuPeriodicRenderer(second.canvas, win, assets, width, height, [], true, true);
            try {
              standard.draw(options, true);
              const reference = await standard.capture();
              direct.draw(options, true);
              const actual = await direct.capture();
              if (!reference || !actual) throw new Error('WebGPU capture failed.');
              if (!packed.triangleVertexCount) throw new Error('The reference scene has no triangles.');
              const colors = new Set<string>();
              let absolute = 0;
              let mismatch = 0;
              let checksum = 0;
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
              out.push({
                orientation,
                gridVisible,
                rotated: isRotated,
                view,
                mean: absolute / (width * height * 3),
                mismatch: mismatch / (width * height),
                checksum,
              });
            } finally {
              standard.destroy();
              direct.destroy();
              first.destroy();
              second.destroy();
            }
          }
        }
      }
      return out;
    });

    for (const result of results) {
      if (result.fallback) continue;
      expect(result.mean!).toBeLessThanOrEqual(2);
      expect(result.mismatch!).toBeLessThanOrEqual(0.03);
    }
    for (const orientation of ['pointy', 'flat']) {
      const without = results.find((r) => r.orientation === orientation && r.rotated && !r.gridVisible);
      const withGrid = results.find((r) => r.orientation === orientation && r.rotated && r.gridVisible);
      expect(without?.checksum).not.toBe(withGrid?.checksum);
    }
    const firstPointy = results.find((r) => r.orientation === 'pointy' && r.view === 'rotated' && !r.gridVisible);
    const firstFlat = results.find((r) => r.orientation === 'flat' && r.view === 'rotated' && !r.gridVisible);
    expect(firstPointy?.checksum).not.toBe(firstFlat?.checksum);
  });

  test('all general periodic WGSL shaders match packed WebGPU references with and without grid lines', async ({
    page,
  }) => {
    await page.setViewportSize({ width: 320, height: 240 });
    await page.goto('/instruments/tiling-workbench?book=periodic');

    const generalResults = await page.evaluate(async () => {
      const load = (specifier: string) => import(/* @vite-ignore */ specifier);
      const { initializeNativeCore } = await load('/src/lean/core.ts');
      const { generateFlatGeometryAsync } = await load('/src/tilings/scene/visible-geometry.ts');
      const { packScene } = await load('/src/tilings/draw/gpu/packing.ts');
      const { createWebGpuRenderer, createWebGpuGeneralPeriodicRenderer } = await load('/src/tilings/draw/gpu/webgpu.ts');
      const { generalPeriodicWindow, loadGeneralPeriodicAssets } = await load('/src/tilings/draw/gpu/periodic/general-wgsl.ts');
      const { INITIAL_STATE } = await load('/src/tilings/scene/state.ts');

      await initializeNativeCore();
      const width = 320;
      const height = 240;
      function surface() {
        let texture: GPUTexture | undefined;
        return {
          canvas: {
            width,
            height,
            getContext: () => ({
              configure: ({ device, format, usage }: { device: GPUDevice; format: GPUTextureFormat; usage: GPUTextureUsageFlags }) => {
                texture?.destroy();
                texture = device.createTexture({ size: [width, height], format, usage });
              },
              getCurrentTexture: () => texture,
            }),
          },
          destroy: () => texture?.destroy(),
        };
      }

      const nearZero = (2 + Math.sqrt(2)) / 70;
      const cases: Array<[string, Record<string, unknown>]> = [
        ['square', {}],
        ['triangular', { triangleType: 'equilateral' }],
        ...[0, 0.99e-9 * nearZero, 1.01e-9 * nearZero, 1].map(
          (truncationLevel): [string, Record<string, unknown>] => ['truncated-square', { truncationLevel }],
        ),
        ['trihexagonal', {}],
        ['elongated-triangular', {}],
        ['snub-hexagonal', { snubChirality: 'right' }],
        ['truncated-hexagonal', {}],
        ['snub-square', {}],
        ['rhombitrihexagonal', {}],
        ['truncated-trihexagonal', {}],
      ];

      const out: Array<{ type: string; gridVisible: boolean; checksum: number; mean: number; mismatch: number }> = [];
      for (const [type, params] of cases) {
        for (const gridVisible of [false, true]) {
          const options = {
            ...INITIAL_STATE,
            tileSize: 35,
            zoomLevel: 0.8,
            panX: 61,
            panY: -37,
            rotation: 23,
            patternParams: { ...INITIAL_STATE.patternParams, ...params },
            renderStyle: { ...INITIAL_STATE.renderStyle, gridVisible, groutWidth: 0.12 },
          };
          const assets = await loadGeneralPeriodicAssets(type, options);
          const win = generalPeriodicWindow(type, options, width, height, assets.metadata);
          if (!win) throw new Error(`${type} ${JSON.stringify(params)} was unexpectedly rejected.`);
          const source = await generateFlatGeometryAsync(type, options, width, height, width * 0.75, height * 0.75);
          const packed = packScene(source, options);
          const first = surface();
          const second = surface();
          const standard = await createWebGpuRenderer(first.canvas, packed, width, height, [], true, true);
          const direct = await createWebGpuGeneralPeriodicRenderer(second.canvas, type, win, assets, width, height, [], true, true);
          try {
            standard.draw(options, true);
            const reference = await standard.capture();
            direct.draw(options, true);
            const actual = await direct.capture();
            if (!reference || !actual) throw new Error('WebGPU capture failed.');
            let absolute = 0;
            let mismatch = 0;
            let checksum = 0;
            const colors = new Set<string>();
            for (let index = 0; index < reference.length; index += 4) {
              colors.add(`${reference[index]},${reference[index + 1]},${reference[index + 2]}`);
              checksum = (Math.imul(checksum, 31) + reference[index] + reference[index + 1] * 3 + reference[index + 2] * 7) >>> 0;
              let worst = 0;
              for (let channel = 0; channel < 3; channel++) {
                const delta = Math.abs(reference[index + channel] - actual[index + channel]);
                absolute += delta;
                worst = Math.max(worst, delta);
              }
              if (worst > 24) mismatch++;
            }
            if (colors.size < 3) throw new Error(`${type} produced a blank or monochrome reference.`);
            out.push({
              type,
              gridVisible,
              checksum,
              mean: absolute / (width * height * 3),
              mismatch: mismatch / (width * height),
            });
          } finally {
            standard.destroy();
            direct.destroy();
            first.destroy();
            second.destroy();
          }
        }
      }
      return out;
    });

    for (const result of generalResults) {
      expect(result.mean).toBeLessThanOrEqual(2);
      expect(result.mismatch).toBeLessThanOrEqual(0.03);
    }
    for (let index = 0; index < generalResults.length; index += 2) {
      expect(generalResults[index].checksum).not.toBe(generalResults[index + 1].checksum);
    }
  });

  for (const mode of ['default', 'off', 'missing', 'mismatched', 'recovery', 'no-webgpu'] as const) {
    test(`InteractiveGpuRuntime periodic WGSL selection in "${mode}" mode`, async ({ page }) => {
      await page.setViewportSize({ width: 360, height: 240 });
      await page.route('**/__wgsl_test**', (route) =>
        route.fulfill({ contentType: 'text/html', body: '<!doctype html>' }),
      );
      if (mode === 'missing') {
        await page.route(
          (url) => url.pathname.endsWith('/lean-wgsl/hexagonal.wgsl'),
          (route) => route.fulfill({ status: 404, body: 'missing' }),
        );
      }
      if (mode === 'mismatched') {
        await page.route(
          (url) => url.pathname.endsWith('/lean-wgsl/hexagonal.wgsl'),
          (route) =>
            route.fulfill({
              contentType: 'text/javascript',
              body: 'export default "mismatched shader";',
            }),
        );
      }
      if (mode === 'no-webgpu') {
        await page.addInitScript(() => {
          Object.defineProperty(navigator, 'gpu', { value: undefined });
        });
      } else {
        await page.addInitScript(() => {
          const requestAdapter = navigator.gpu.requestAdapter.bind(navigator.gpu);
          navigator.gpu.requestAdapter = async (...args) => {
            const adapter = await requestAdapter(...args);
            if (!adapter) return null;
            return new Proxy(adapter, {
              get(target, key) {
                if (key === 'info') {
                  return {
                    vendor: target.info.vendor,
                    architecture: target.info.architecture,
                    description: target.info.description,
                    isFallbackAdapter: false,
                  };
                }
                const value = Reflect.get(target, key, target);
                return typeof value === 'function' ? value.bind(target) : value;
              },
            });
          };
        });
      }

      const flag = mode === 'off' ? '?periodicWgsl=0' : '';
      await page.goto(`/__wgsl_test${flag}`);

      const result = await page.evaluate(async (currentMode) => {
        const load = (specifier: string) => import(/* @vite-ignore */ specifier);
        await load('/src/lean/browser.ts');
        const { InteractiveGpuRuntime } = await load('/src/tilings/draw/gpu/runtime.ts');
        const { INITIAL_STATE } = await load('/src/tilings/scene/state.ts');
        const width = 360;
        const height = 240;
        let texture: GPUTexture | undefined;
        const surfaces = {
          webgpu: {
            width,
            height,
            getContext: () => ({
              configure: ({ device, format, usage }: { device: GPUDevice; format: GPUTextureFormat; usage: GPUTextureUsageFlags }) => {
                texture?.destroy();
                texture = device.createTexture({ size: [width, height], format, usage });
              },
              getCurrentTexture: () => texture,
            }),
          },
          webgl2: Object.assign(document.createElement('canvas'), { width, height }),
        };

        const runtime = new InteractiveGpuRuntime(currentMode === 'no-webgpu' ? 'auto' : 'webgpu');
        const OriginalWorker = window.Worker;
        let workerStarts = 0;
        window.Worker = class extends OriginalWorker {
          constructor(url: string | URL, opts?: WorkerOptions) {
            workerStarts++;
            super(url, opts);
          }
        } as typeof Worker;

        const options =
          currentMode === 'recovery'
            ? { ...INITIAL_STATE, panX: 100000000, panY: -100000000 }
            : INITIAL_STATE;

        try {
          const first = await runtime.render('hexagonal', options, width, height, 1, surfaces);
          const moved =
            currentMode === 'default'
              ? await runtime.render('hexagonal', { ...options, panX: 20 }, width, height, 1, surfaces)
              : null;
          const second =
            currentMode === 'default' || currentMode === 'off' || currentMode === 'no-webgpu'
              ? await runtime.render('square', options, width, height, 1, surfaces)
              : null;
          const recovered =
            currentMode === 'recovery'
              ? await runtime.render('hexagonal', INITIAL_STATE, width, height, 1, surfaces)
              : null;
          const nearZeroFallback =
            currentMode === 'off'
              ? await runtime.render(
                  'truncated-square',
                  {
                    ...INITIAL_STATE,
                    tileSize: 35,
                    zoomLevel: 0.8,
                    panX: 61,
                    panY: -37,
                    rotation: 23,
                    patternParams: {
                      ...INITIAL_STATE.patternParams,
                      truncationLevel: (1.01e-9 * (2 + Math.sqrt(2))) / 70,
                    },
                  },
                  width,
                  height,
                  1,
                  surfaces,
                )
              : null;

          const periodic: Array<{ type: string; detail: string; tileCount: number }> = [];
          if (currentMode === 'default') {
            const settings = {
              ...INITIAL_STATE,
              patternParams: { ...INITIAL_STATE.patternParams, truncationLevel: 0.5 },
            };
            const truncated = await runtime.render('truncated-square', settings, width, height, 1, surfaces);
            periodic.push({
              type: 'truncated-square',
              detail: truncated.rendererDetail,
              tileCount: truncated.tileCount,
            });
          }

          return { first, moved, second, recovered, nearZeroFallback, periodic, workerStarts };
        } finally {
          window.Worker = OriginalWorker;
          runtime.destroy();
          texture?.destroy();
        }
      }, mode);

      if (mode === 'default') {
        expect(result.first.rendererDetail).toBe('Lean-generated periodic WGSL');
        expect(result.first.tileCount).toBe(-1);
        expect(result.moved.rendererDetail).toBe('Lean-generated periodic WGSL');
        expect(result.moved.prepared).toBe(false);
        expect(result.second.kind).toBe('webgpu');
        expect(result.second.rendererDetail).toBe('Lean-generated periodic WGSL');
        expect(result.workerStarts).toBe(0);
        for (const item of result.periodic) {
          expect(item.detail).toBe('Lean-generated periodic WGSL');
          expect(item.tileCount).toBe(-1);
        }
      } else {
        expect(result.first.rendererDetail).not.toBe('Lean-generated periodic WGSL');
        expect(result.first.kind).toBe(mode === 'no-webgpu' ? 'webgl2' : 'webgpu');
        if (result.second) {
          expect(result.second.rendererDetail).not.toBe('Lean-generated periodic WGSL');
          expect(result.second.kind).toBe(mode === 'no-webgpu' ? 'webgl2' : 'webgpu');
        }
        if (mode === 'off') {
          expect(result.nearZeroFallback.kind).toBe('webgpu');
          expect(result.nearZeroFallback.tileCount).toBeGreaterThan(0);
        }
        if (mode !== 'off') {
          expect(result.first.fallback).toBeTruthy();
        }
        if (mode === 'recovery') {
          expect(result.recovered.rendererDetail).toBe('Lean-generated periodic WGSL');
          expect(result.recovered.fallback).toBeNull();
        }
      }
    });
  }
});
