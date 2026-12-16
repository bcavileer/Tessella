import { readFile } from 'node:fs/promises';
import { expect, test } from '@playwright/test';

test.describe('Penrose P2/P3 rendering, cancellation, and rotation integration', { tag: ['@gpu'] }, () => {
  test('culled async grid rendering matches unculled reference and skips off-screen strokes', async ({
    page,
  }) => {
    await page.goto('/instruments/tiling-workbench?book=aperiodic');
    const comparisons = await page.evaluate(async () => {
      const load = (specifier: string) => import(/* @vite-ignore */ specifier);
      const { INITIAL_STATE } = await load('/src/tilings/scene/state.ts');
      const { effectivePan, renderRotation } = await load('/src/tilings/scene/view-transform.ts');
      const { generateGeometryAsync } = await load('/src/tilings/scene/visible-geometry.ts');
      const { TilingRenderer } = await load('/src/tilings/draw/canvas/renderer.ts');
      const results = [];
      for (const [variant, ratio, rotation, pan, gridWidth] of [
        ['P2', 1, 37, 250, 0.75],
        ['P3', 2, 73, -1e9, 2],
      ] as const) {
        const width = 400;
        const height = 300;
        const pad = 8;
        const options = {
          ...INITIAL_STATE,
          zoomLevel: 0.38,
          rotation,
          panX: pan,
          panY: -pan,
          patternParams: { ...INITIAL_STATE.patternParams, penroseType: variant, iterations: 6 },
          renderStyle: { ...INITIAL_STATE.renderStyle, gridVisible: true, gridWidth },
        };
        const scene = await generateGeometryAsync('penrose', options, width, height, pad, pad);
        const canvas = document.createElement('canvas');
        canvas.width = (width + 2 * pad) * ratio;
        canvas.height = (height + 2 * pad) * ratio;
        const ctx = canvas.getContext('2d', { willReadFrequently: true })!;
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
        ctx.rotate((renderRotation(options) * Math.PI) / 180);
        ctx.scale(options.zoomLevel, options.zoomLevel);
        ctx.translate(panOffset.x - width / 2 + origin.x, panOffset.y - height / 2 + origin.y);
        ctx.strokeStyle = options.renderStyle.gridColor;
        ctx.lineWidth = gridWidth / options.zoomLevel;
        for (const { tile } of scene) {
          ctx.beginPath();
          ctx.moveTo(tile.vertices[0].x - origin.x, tile.vertices[0].y - origin.y);
          for (const point of tile.vertices.slice(1)) {
            ctx.lineTo(point.x - origin.x, point.y - origin.y);
          }
          ctx.closePath();
          ctx.stroke();
        }
        ctx.restore();
        const expected = ctx.getImageData(0, 0, canvas.width, canvas.height).data;

        let strokes = 0;
        const originalStroke = ctx.stroke.bind(ctx);
        ctx.stroke = ((...args: Parameters<CanvasRenderingContext2D['stroke']>) => {
          strokes++;
          return originalStroke(...args);
        }) as CanvasRenderingContext2D['stroke'];

        const renderer = new TilingRenderer(ctx, width, height, pad, pad);
        for (const reused of [false, true]) {
          reset();
          strokes = 0;
          const result = await renderer.renderGeometryAsync(scene, options, () => true, true);
          const actual = ctx.getImageData(0, 0, canvas.width, canvas.height).data;
          let changed = 0;
          let max = 0;
          for (let i = 0; i < actual.length; i += 4) {
            let worst = 0;
            for (let c = 0; c < 4; c++) worst = Math.max(worst, Math.abs(actual[i + c] - expected[i + c]));
            if (worst) changed++;
            max = Math.max(max, worst);
          }
          results.push({
            variant,
            ratio,
            reused,
            tiles: scene.length,
            strokes,
            changed,
            max,
            pixels: canvas.width * canvas.height,
            rendered: result !== null,
          });
        }
      }
      return results;
    });

    for (const comparison of comparisons) {
      expect(comparison.rendered && comparison.tiles > 0).toBe(true);
      expect(comparison.max).toBeLessThanOrEqual(32);
      expect(comparison.changed / comparison.pixels).toBeLessThan(0.01);
    }
    expect(comparisons.some(({ strokes, tiles }) => strokes < tiles)).toBe(true);
  });

  for (const [variant, panX, panY, ratio, rotation, gridWidth] of [
    ['P2', -1000000000, -1000000000, 1, 0, 0.75],
    ['P3', 250, -300, 1.8, 37, 2],
  ] as const) {
    test(`${variant} composite parity across Canvas, WebGL2, and WebGPU stand-in (DPR ${ratio})`, async ({
      browser,
      baseURL,
    }) => {
      const images: Array<{ width: number; height: number; data: Buffer }> = [];
      for (const renderer of ['canvas', 'webgl2', 'webgpu'] as const) {
        const context = await browser.newContext({
          viewport: { width: 900, height: 600 },
          deviceScaleFactor: ratio,
        });
        const page = await context.newPage();
        const errors: string[] = [];
        page.on('pageerror', (error) => errors.push(error.message));
        await page.addInitScript((selection) => {
          localStorage.setItem('tessella.renderer.v1', selection);
        }, renderer);
        if (renderer === 'webgpu') {
          await page.addInitScript(() => {
            const original = HTMLCanvasElement.prototype.getContext;
            HTMLCanvasElement.prototype.getContext = function (
              this: HTMLCanvasElement,
              kind: string,
              ...args: unknown[]
            ) {
              if (kind !== 'webgpu') {
                return (original as (...a: unknown[]) => unknown).call(this, kind, ...args);
              }
              let texture: GPUTexture | undefined;
              return {
                configure: ({
                  device,
                  format,
                  usage,
                }: {
                  device: GPUDevice;
                  format: GPUTextureFormat;
                  usage: GPUTextureUsageFlags;
                }) => {
                  texture?.destroy();
                  texture = device.createTexture({ size: [this.width, this.height], format, usage });
                },
                getCurrentTexture: () => texture,
              };
            } as typeof HTMLCanvasElement.prototype.getContext;
          });
        }

        const url = new URL('instruments/tiling-workbench?book=aperiodic', baseURL);
        url.search = new URLSearchParams({
          tiling: 'penrose',
          penroseType: variant,
          iterations: '4',
          zoom: '0.4',
          panX: String(panX),
          panY: String(panY),
          rotation: String(rotation),
          renderStyle: JSON.stringify({
            gridVisible: true,
            gridColor: '#000000',
            gridWidth,
            groutWidth: 0.12,
          }),
        }).toString();

        await page.goto(url.href);
        await page.locator(`canvas[data-composite-renderer="${renderer}"]`).waitFor({ timeout: 30_000 });
        const { width, height, rgba } = await page
          .locator('canvas[data-active-renderer="true"]')
          .evaluate((element) => {
            const canvas = element as HTMLCanvasElement;
            const pixels = canvas.getContext('2d')!.getImageData(0, 0, canvas.width, canvas.height);
            const bytes = new Uint8Array(pixels.data.buffer);
            let binary = '';
            for (let i = 0; i < bytes.length; i += 0x8000) {
              binary += String.fromCharCode(...Array.from(bytes.subarray(i, i + 0x8000)));
            }
            return { width: pixels.width, height: pixels.height, rgba: btoa(binary) };
          });

        expect(errors).toEqual([]);
        images.push({ width, height, data: Buffer.from(rgba, 'base64') });
        await context.close();
      }

      for (const [, image] of [
        ['WebGL', images[1]],
        ['WebGPU stand-in', images[2]],
      ] as const) {
        expect(image.width).toBe(images[0].width);
        expect(image.height).toBe(images[0].height);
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
        expect(total / (pixels * 3)).toBeLessThan(1);
        expect(mismatch / pixels).toBeLessThan(0.01);
      }
    });
  }

  test('cancellation retains the prior frame, exports the displayed zoom, and switching tilings supersedes pending work', async ({
    browser,
    baseURL,
  }) => {
    const context = await browser.newContext({ viewport: { width: 900, height: 600 } });
    const page = await context.newPage();
    await page.addInitScript(() => {
      localStorage.setItem('tessella.renderer.v1', 'canvas');
      const OriginalWorker = window.Worker;
      let requests = 0;
      window.Worker = class extends OriginalWorker {
        override postMessage(message: unknown, transfer?: StructuredSerializeOptions | Transferable[]) {
          requests++;
          if (requests === 1) return super.postMessage(message, transfer as StructuredSerializeOptions);
          window.setTimeout(() => {
            try {
              super.postMessage(message, transfer as StructuredSerializeOptions);
            } catch {
              // terminated on cancellation
            }
          }, 1500);
        }
      } as typeof Worker;
    });

    try {
      await page.goto(new URL('instruments/tiling-workbench?book=aperiodic&tiling=penrose&penroseType=P3&iterations=4&zoom=0.4', baseURL).href);
      const canvas = page.locator('canvas[data-composite-renderer="canvas"]');
      await canvas.waitFor({ timeout: 30_000 });
      const previous = await canvas.evaluate((el) => (el as HTMLCanvasElement).toDataURL());

      await page.getByTitle('Zoom Out').click();
      await page.getByRole('button', { name: 'Cancel', exact: true }).click({ timeout: 5_000 });
      expect(await canvas.evaluate((el) => (el as HTMLCanvasElement).toDataURL())).toBe(previous);
      await expect(page.getByText(/Rendering failed: Rendering cancelled/)).toBeVisible();

      await page.getByRole('button', { name: 'Export Image' }).click();
      await page.getByRole('combobox', { name: 'Export Format' }).click();
      await page.getByRole('option', { name: /SVG/ }).click();
      const downloadPromise = page.waitForEvent('download');
      await page.getByRole('button', { name: 'Download' }).click();
      const heldSvg = await readFile((await (await downloadPromise).path())!, 'utf8');
      expect(heldSvg).toContain('scale(0.4)');

      await page.getByTitle('Zoom In').click();
      await expect(page.getByText(/Rendering failed: Rendering cancelled/)).toBeHidden({ timeout: 30_000 });
      await expect(page.getByRole('button', { name: 'Cancel', exact: true })).toBeHidden({ timeout: 30_000 });

      await page.getByTitle('Zoom Out').click();
      await expect(page.getByRole('button', { name: 'Cancel', exact: true })).toBeVisible({ timeout: 5_000 });
      await page.getByRole('combobox', { name: /^Pattern:/ }).click();
      await page.getByRole('option', { name: /^Square Tiling/i }).click();
      await page
        .locator('canvas[data-active-renderer="true"]:not([data-composite-renderer])')
        .waitFor({ timeout: 30_000 });
      await expect(page.getByRole('button', { name: 'Cancel', exact: true })).toBeHidden({ timeout: 5_000 });
    } finally {
      await context.close();
    }
  });

  test('worker failure retains the prior frame and recovers on the next request', async ({
    browser,
    baseURL,
  }) => {
    const context = await browser.newContext({ viewport: { width: 900, height: 600 } });
    const page = await context.newPage();
    await page.addInitScript(() => {
      localStorage.setItem('tessella.renderer.v1', 'canvas');
      const OriginalWorker = window.Worker;
      let requests = 0;
      window.Worker = class extends OriginalWorker {
        override postMessage(message: unknown, transfer?: StructuredSerializeOptions | Transferable[]) {
          if (++requests === 2) throw new Error('Injected geometry failure');
          return super.postMessage(message, transfer as StructuredSerializeOptions);
        }
      } as typeof Worker;
    });

    try {
      await page.goto(new URL('instruments/tiling-workbench?book=aperiodic&tiling=penrose&penroseType=P2&iterations=4&zoom=0.4', baseURL).href);
      const canvas = page.locator('canvas[data-composite-renderer="canvas"]');
      await canvas.waitFor({ timeout: 30_000 });
      const before = await canvas.evaluate((el) => (el as HTMLCanvasElement).toDataURL());

      await page.getByTitle('Zoom Out').click();
      await expect(page.getByText(/Injected geometry failure/)).toBeVisible({ timeout: 5_000 });
      expect(await canvas.evaluate((el) => (el as HTMLCanvasElement).toDataURL())).toBe(before);

      await page.getByTitle('Zoom In').click();
      await expect(page.getByText(/Injected geometry failure/)).toBeHidden({ timeout: 30_000 });
    } finally {
      await context.close();
    }
  });

  for (const renderer of ['canvas', 'webgl2'] as const) {
    test(`P3 ${renderer} rotation animates multiple frames from a single geometry request`, async ({
      browser,
      baseURL,
    }) => {
      const context = await browser.newContext({ viewport: { width: 900, height: 600 } });
      const page = await context.newPage();
      await page.addInitScript((selection) => {
        localStorage.setItem('tessella.renderer.v1', selection);
        const win = window as unknown as { geometryRequests: number; packedEdges: number[] };
        win.geometryRequests = 0;
        win.packedEdges = [];
        const OriginalWorker = window.Worker;
        window.Worker = class extends OriginalWorker {
          constructor(url: string | URL, opts?: WorkerOptions) {
            super(url, opts);
            this.addEventListener('message', (event: MessageEvent) => {
              if (event.data?.packed) win.packedEdges.push(event.data.packed.edgeCount);
            });
          }
          override postMessage(message: unknown, transfer?: StructuredSerializeOptions | Transferable[]) {
            win.geometryRequests++;
            return super.postMessage(message, transfer as StructuredSerializeOptions);
          }
        } as typeof Worker;
      }, renderer);

      try {
        const url = new URL('instruments/tiling-workbench?book=aperiodic', baseURL);
        url.search = new URLSearchParams({
          tiling: 'penrose',
          penroseType: 'P3',
          iterations: '3',
          zoom: '0.5',
          panX: '200',
          playing: 'true',
          motion: JSON.stringify({ rotate: true, rotationSpeed: 0.1 }),
        }).toString();

        await page.goto(url.href);
        const canvas = page.locator(`canvas[data-composite-renderer="${renderer}"]`);
        await canvas.waitFor({ timeout: 30_000 });

        for (let frame = 0; frame < 3; frame++) {
          const before = await canvas.evaluate((el) => (el as HTMLCanvasElement).toDataURL());
          await page.waitForFunction(
            (previous) => {
              const element = document.querySelector('canvas[data-composite-renderer]');
              return element instanceof HTMLCanvasElement && element.toDataURL() !== previous;
            },
            before,
            { timeout: 10_000 },
          );
        }

        const stats = await page.evaluate(() => {
          const win = window as unknown as { geometryRequests: number; packedEdges: number[] };
          return { requests: win.geometryRequests, packedEdges: win.packedEdges };
        });
        expect(stats.requests).toBe(1);
        if (renderer === 'webgl2') {
          expect(stats.packedEdges).toEqual([0]);
        }
      } finally {
        await context.close();
      }
    });
  }
});
