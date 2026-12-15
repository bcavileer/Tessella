import { readFile } from 'node:fs/promises';
import type { Page } from '@playwright/test';
import { test, expect } from './fixtures';

async function pngMatchesCanvasExactly(page: Page, pngBase64: string): Promise<boolean> {
  return page.evaluate(async (encoded) => {
    const image = new Image();
    image.src = `data:image/png;base64,${encoded}`;
    await image.decode();
    const canvas = document.querySelector('canvas[data-active-renderer="true"]');
    if (!(canvas instanceof HTMLCanvasElement) ||
        image.width !== canvas.width || image.height !== canvas.height) return false;

    const readPixels = async (source: CanvasImageSource, width: number, height: number) => {
      const sample = document.createElement('canvas');
      sample.width = width;
      sample.height = height;
      const context = sample.getContext('2d');
      if (!context) return null;
      context.drawImage(source, 0, 0);
      return context.getImageData(0, 0, width, height).data;
    };

    const visibleImage = new Image();
    visibleImage.src = canvas.toDataURL();
    await visibleImage.decode();
    const exportedPixels = await readPixels(image, image.width, image.height);
    const visiblePixels = await readPixels(visibleImage, canvas.width, canvas.height);
    return exportedPixels !== null && visiblePixels !== null &&
      exportedPixels.length === visiblePixels.length &&
      exportedPixels.every((pixel, index) => pixel === visiblePixels[index]);
  }, pngBase64);
}

async function inspectPng(page: Page, pngBase64: string): Promise<{
  width: number;
  height: number;
  hasVisibleVariation: boolean;
}> {
  return page.evaluate(async (encoded) => {
    const image = new Image();
    image.src = `data:image/png;base64,${encoded}`;
    await image.decode();
    const sample = document.createElement('canvas');
    sample.width = image.width;
    sample.height = image.height;
    const context = sample.getContext('2d');
    if (!context) throw new Error('Canvas 2D is unavailable for PNG inspection.');
    context.drawImage(image, 0, 0);
    const { data } = context.getImageData(0, 0, image.width, image.height);
    const firstPixel = Array.from(data.slice(0, 4));
    let hasVisibleVariation = false;
    for (let index = 4; index < data.length; index += 4) {
      if (firstPixel.some((value, channel) => data[index + channel] !== value)) {
        hasVisibleVariation = true;
        break;
      }
    }
    return { width: image.width, height: image.height, hasVisibleVariation };
  }, pngBase64);
}

test.describe('Figure exports', () => {
  test('PNG export matches the active canvas', async ({ page, explorer }) => {
    let matchesCanvas = false;

    await test.step('Given a rendered hexagonal tiling', async () => {
      await explorer.goto('?tiling=hexagonal');
      await expect.poll(() => explorer.canvasCoverage()).toBeGreaterThan(0.5);
    });

    await test.step('When the reader downloads the current canvas as PNG', async () => {
      await page.getByRole('button', { name: 'Export Image', exact: true }).click();
      await page.getByRole('combobox', { name: 'Export Format' }).click();
      await page.getByRole('option', { name: /PNG/ }).click();
      await page.getByRole('combobox', { name: 'Export Size' }).click();
      await page.getByRole('option', { name: 'Current Canvas' }).click();
      const download = page.waitForEvent('download');
      await page.getByRole('button', { name: 'Download', exact: true }).click();
      const png = await readFile(await (await download).path());
      matchesCanvas = await pngMatchesCanvasExactly(page, png.toString('base64'));
    });

    await test.step('Then the downloaded image preserves the visible geometry', async () => {
      expect(matchesCanvas).toBe(true);
    });
  });

  test('PNG export renders a nonblank current view with WebGL2 active', async ({
    page,
    explorer,
  }) => {
    let exported: Awaited<ReturnType<typeof inspectPng>> | null = null;
    let canvasSize: { width: number; height: number } | null = null;

    await test.step('Given a rendered view with WebGL2 selected', async () => {
      await explorer.goto('?tiling=hexagonal');
      await page.getByRole('button', { name: 'Diagnostics' }).click();
      await page.getByLabel('Renderer', { exact: true }).selectOption('webgl2');
      await expect(page.locator(
        'canvas[data-active-renderer="true"][aria-hidden="true"]',
      )).toBeAttached();
      await page.keyboard.press('Escape');
      canvasSize = await page.locator(
        'canvas[data-active-renderer="true"][aria-hidden="true"]',
      ).evaluate((element) => {
        const canvas = element as HTMLCanvasElement;
        return { width: canvas.width, height: canvas.height };
      });
    });

    await test.step('When the reader downloads the current canvas as PNG', async () => {
      await page.getByRole('button', { name: 'Export Image', exact: true }).click();
      await page.getByRole('combobox', { name: 'Export Format' }).click();
      await page.getByRole('option', { name: /PNG/ }).click();
      await page.getByRole('combobox', { name: 'Export Size' }).click();
      await page.getByRole('option', { name: 'Current Canvas' }).click();
      const download = page.waitForEvent('download');
      await page.getByRole('button', { name: 'Download', exact: true }).click();
      const png = await readFile(await (await download).path());
      exported = await inspectPng(page, png.toString('base64'));
    });

    await test.step('Then the export has the selected canvas size and visible geometry', async () => {
      expect(canvasSize).not.toBeNull();
      expect(exported).toMatchObject({
        ...canvasSize,
        hasVisibleVariation: true,
      });
    });
  });

  test('P1 SVG export remains consistent with the displayed patch', async ({
    page,
    explorer,
  }) => {
    let exportSummary: {
      isSvg: boolean;
      hasViewBox: boolean;
      polygonCount: number;
      hasGroutColor: boolean;
      hasGridColor: boolean;
      hasEmbeddedRaster: boolean;
      rotationDegrees: number | null;
    } | null = null;
    const renderStyle = encodeURIComponent(JSON.stringify({
      groutColor: '#14213d',
      groutWidth: 0.1,
      gridVisible: true,
      gridColor: '#fca311',
      gridWidth: 1.25,
    }));

    await test.step('Given a rendered Penrose P1 patch', async () => {
      await explorer.goto(
        `?tiling=penrose&penroseType=P1&iterations=4&tileSize=41&rotation=15&colorScheme=sunset&renderStyle=${renderStyle}`,
      );
      await expect.poll(() => explorer.canvasCoverage()).toBeGreaterThan(0.5);
    });

    await test.step('When the reader downloads the current canvas as SVG', async () => {
      await page.getByRole('button', { name: 'Export Image', exact: true }).click();
      await page.getByRole('combobox', { name: 'Export Format' }).click();
      await page.getByRole('option', { name: /SVG/ }).click();
      await page.getByRole('combobox', { name: 'Export Size' }).click();
      await page.getByRole('option', { name: 'Current Canvas' }).click();
      const download = page.waitForEvent('download');
      await page.getByRole('button', { name: 'Download', exact: true }).click();
      const svg = await readFile(await (await download).path(), 'utf8');
      exportSummary = await page.evaluate((text) => {
        const document = new DOMParser().parseFromString(text, 'image/svg+xml');
        const root = document.documentElement;
        const viewBox = root.getAttribute('viewBox')?.split(/\s+/).map(Number);
        const transform = root.querySelector('g')?.getAttribute('transform') ?? '';
        const rotation = transform.match(/rotate\(([-+\d.eE]+)\)/);
        return {
          isSvg: root.localName === 'svg' && !document.querySelector('parsererror'),
          hasViewBox: Boolean(viewBox && viewBox.length === 4 &&
            viewBox[2] > 0 && viewBox[3] > 0),
          polygonCount: root.querySelectorAll('polygon[points]').length,
          hasGroutColor: Boolean(root.querySelector('rect[fill="#14213d"]')),
          hasGridColor: Boolean(root.querySelector('polygon[stroke="#fca311"]')),
          hasEmbeddedRaster: root.querySelector('image') !== null,
          rotationDegrees: rotation ? Number(rotation[1]) : null,
        };
      }, svg);
    });

    await test.step('Then the export retains the visible Penrose geometry', async () => {
      expect(exportSummary).toMatchObject({
        isSvg: true,
        hasViewBox: true,
        hasGroutColor: true,
        hasGridColor: true,
        hasEmbeddedRaster: false,
      });
      expect(exportSummary?.polygonCount).toBeGreaterThan(0);
      expect(exportSummary?.rotationDegrees).toBe(15);
    });
  });
});
