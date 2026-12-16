import { expect, test, type Browser } from '@playwright/test';

const TILINGS = ['square', 'snub-square', 'penrose'] as const;
const RATIOS = [1, 1.8] as const;
const MAX_MEAN_ERROR = 4.5;
const MAX_MISMATCH = 0.065;

async function captureFrame(
  browser: Browser,
  baseURL: string,
  ratio: number,
  tiling: string,
  renderer: 'canvas' | 'webgl2',
  rotationCenter?: 'pattern' | 'view',
) {
  const context = await browser.newContext({
    viewport: { width: 900, height: 600 },
    deviceScaleFactor: ratio,
  });
  const page = await context.newPage();
  await page.addInitScript((selection) => {
    localStorage.setItem('tessella.renderer.v1', selection);
  }, renderer);
  const errors: string[] = [];
  page.on('console', (message) => {
    if (message.type() === 'error') errors.push(message.text());
  });
  page.on('pageerror', (error) => errors.push(error.message));

  try {
    const target = new URL('instruments/tiling-workbench?book=periodic', baseURL);
    const params: Record<string, string> = {
      tiling,
      tileSize: '40',
      zoom: '1',
      colorScheme: 'sunset',
      renderStyle: JSON.stringify({
        groutColor: '#f9fafb',
        groutWidth: 0.08,
        gridVisible: false,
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
      await page
        .locator('canvas[data-active-renderer="true"]:not([aria-hidden="true"])')
        .waitFor();
    } else {
      await page
        .locator('canvas[data-active-renderer="true"][aria-hidden="true"]')
        .waitFor({ state: 'attached', timeout: 15_000 });
    }

    await page.waitForFunction(
      () => {
        const canvas = document.querySelector('canvas[data-active-renderer="true"]');
        if (!(canvas instanceof HTMLCanvasElement) || !canvas.width || !canvas.height) return false;
        const scratch = document.createElement('canvas');
        scratch.width = canvas.width;
        scratch.height = canvas.height;
        const context2d = scratch.getContext('2d');
        if (!context2d) return false;
        context2d.drawImage(canvas, 0, 0);
        const { data } = context2d.getImageData(0, 0, canvas.width, canvas.height);
        const colors = new Set<string>();
        let checksum = 0;
        for (let index = 0; index < data.length; index += 4 * 97) {
          colors.add(`${data[index]},${data[index + 1]},${data[index + 2]}`);
          checksum =
            (Math.imul(checksum, 31) + data[index] + data[index + 1] * 3 + data[index + 2] * 7) >>>
            0;
        }
        if (colors.size < 2) return false;
        const win = window as unknown as {
          __tessellaGpuParity?: { checksum: number | null; stableFrames: number };
        };
        const state = (win.__tessellaGpuParity ??= { checksum: null, stableFrames: 0 });
        state.stableFrames = state.checksum === checksum ? state.stableFrames + 1 : 0;
        state.checksum = checksum;
        return state.stableFrames >= 2;
      },
      undefined,
      { timeout: 15_000 },
    );

    const { width, height, rgba } = await page.evaluate(() => {
      const canvas = document.querySelector('canvas[data-active-renderer="true"]') as HTMLCanvasElement;
      const scratch = document.createElement('canvas');
      scratch.width = canvas.width;
      scratch.height = canvas.height;
      const ctx = scratch.getContext('2d')!;
      ctx.drawImage(canvas, 0, 0);
      const bytes = new Uint8Array(ctx.getImageData(0, 0, canvas.width, canvas.height).data.buffer);
      let binary = '';
      for (let i = 0; i < bytes.length; i += 0x8000) {
        binary += String.fromCharCode(...Array.from(bytes.subarray(i, i + 0x8000)));
      }
      return { width: canvas.width, height: canvas.height, rgba: btoa(binary) };
    });

    return { width, height, data: Buffer.from(rgba, 'base64'), errors };
  } finally {
    await context.close();
  }
}

test.describe('Canvas vs WebGL2 rendering parity', { tag: ['@gpu'] }, () => {
  for (const ratio of RATIOS) {
    for (const tiling of TILINGS) {
      test(`${tiling} fill parity at ${ratio}x DPR`, async ({ browser, baseURL }) => {
        const reference = await captureFrame(browser, baseURL!, ratio, tiling, 'canvas');
        const gpu = await captureFrame(browser, baseURL!, ratio, tiling, 'webgl2');

        expect([...reference.errors, ...gpu.errors]).toEqual([]);
        expect(gpu.width).toBe(reference.width);
        expect(gpu.height).toBe(reference.height);

        let absolute = 0;
        let mismatched = 0;
        let interiorPixels = 0;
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
          const interior = [-4, 4, -stride, stride].every((offset) =>
            [0, 1, 2].every(
              (channel) => reference.data[i + channel] === reference.data[i + offset + channel],
            ),
          );
          if (!interior) continue;
          interiorPixels++;
          if (worst > 24) mismatched++;
        }

        expect(interiorPixels).toBeGreaterThan(0);
        expect(absolute / (width * height * 3)).toBeLessThanOrEqual(MAX_MEAN_ERROR);
        expect(mismatched / interiorPixels).toBeLessThanOrEqual(MAX_MISMATCH);
      });
    }
  }

  test('grid stroke coverage matches between Canvas and WebGL2', async ({ page, baseURL }) => {
    await page.goto(baseURL!);
    const gridResults = await page.evaluate(async (origin) => {
      const load = (specifier: string) => import(/* @vite-ignore */ new URL(specifier, origin).href);
      const { TilingRenderer } = await load('src/tilings/draw/canvas/renderer.ts');
      const { generateGeometryAsync } = await load('src/tilings/scene/visible-geometry.ts');
      const { createWebGl2Renderer } = await load('src/tilings/draw/gpu/webgl.ts');
      const { packScene } = await load('src/tilings/draw/gpu/packing.ts');
      const { INITIAL_STATE } = await load('src/tilings/scene/state.ts');

      const cases = [
        { ratio: 1, width: 0.25, rotation: 0 },
        { ratio: 1.8, width: 8, rotation: 17 },
      ];
      return Promise.all(
        cases.map(async ({ ratio, width, rotation }) => {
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
            const readPixels = () => {
              const out = new Uint8Array(size * size * 4);
              gl.readPixels(0, 0, size, size, gl.RGBA, gl.UNSIGNED_BYTE, out);
              return out;
            };
            gpu.draw(off);
            const gpuOff = readPixels();
            gpu.draw(options);
            const gpuOn = readPixels();

            let cpuDarkening = 0;
            let gpuDarkening = 0;
            let difference = 0;
            for (let i = 0; i < cpuOn.length; i += 4) {
              const pixel = i / 4;
              const gpuIndex = ((size - 1 - Math.floor(pixel / size)) * size + (pixel % size)) * 4;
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
        }),
      );
    }, baseURL!);

    for (const result of gridResults) {
      expect(result.cpuDarkening).toBeGreaterThan(0);
      const coverageRatio = result.gpuDarkening / result.cpuDarkening;
      const diffRatio = result.difference / result.cpuDarkening;
      expect(coverageRatio).toBeGreaterThanOrEqual(0.85);
      expect(coverageRatio).toBeLessThanOrEqual(1.2);
      expect(diffRatio).toBeLessThan(0.35);
    }
  });

  for (const center of ['pattern', 'view'] as const) {
    test(`hexagonal ${center} rotation center matches between Canvas and WebGL2`, async ({
      browser,
      baseURL,
    }) => {
      const reference = await captureFrame(browser, baseURL!, 1, 'hexagonal', 'canvas', center);
      const gpu = await captureFrame(browser, baseURL!, 1, 'hexagonal', 'webgl2', center);

      expect([...reference.errors, ...gpu.errors]).toEqual([]);
      expect(gpu.width).toBe(reference.width);
      expect(gpu.height).toBe(reference.height);

      let absolute = 0;
      for (let i = 0; i < reference.data.length; i += 4) {
        for (let c = 0; c < 3; c++) absolute += Math.abs(reference.data[i + c] - gpu.data[i + c]);
      }
      const meanError = absolute / ((reference.data.length / 4) * 3);
      expect(meanError).toBeLessThanOrEqual(MAX_MEAN_ERROR);
    });
  }
});
