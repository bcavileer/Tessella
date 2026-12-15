import { readFile } from 'node:fs/promises';
import type { Page } from '@playwright/test';
import { test, expect } from './fixtures';

async function compareSvgToCanvas(page: Page, svgText: string): Promise<{
  similarity: number;
}> {
  return page.evaluate(async (text) => {
    const source = new Image();
    const url = URL.createObjectURL(new Blob([text], { type: 'image/svg+xml' }));
    try {
      source.src = url;
      await source.decode();
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      if (!(canvas instanceof HTMLCanvasElement) ||
          source.width !== canvas.width || source.height !== canvas.height) {
        return { similarity: 0 };
      }
      const exported = document.createElement('canvas');
      exported.width = source.width;
      exported.height = source.height;
      const exportedContext = exported.getContext('2d');
      if (!exportedContext) {
        return { similarity: 0 };
      }
      const visibleImage = new Image();
      visibleImage.src = canvas.toDataURL();
      await visibleImage.decode();
      const visible = document.createElement('canvas');
      visible.width = canvas.width;
      visible.height = canvas.height;
      const visibleContext = visible.getContext('2d');
      if (!visibleContext) return { similarity: 0 };
      exportedContext.drawImage(source, 0, 0);
      visibleContext.drawImage(visibleImage, 0, 0);
      const exportedPixels = exportedContext.getImageData(0, 0, source.width, source.height).data;
      const visiblePixels = visibleContext.getImageData(0, 0, canvas.width, canvas.height).data;
      const coverage = (pixels: Uint8ClampedArray, reference: Uint8ClampedArray) => {
        let matches = 0;
        const rasterAlignmentTolerance = 2;
        for (let y = 0; y < source.height; y++) {
          for (let x = 0; x < source.width; x++) {
            let matched = false;
            for (let dy = -rasterAlignmentTolerance;
              dy <= rasterAlignmentTolerance && !matched; dy++) {
              for (let dx = -rasterAlignmentTolerance;
                dx <= rasterAlignmentTolerance && !matched; dx++) {
                const neighborX = x + dx;
                const neighborY = y + dy;
                if (neighborX < 0 || neighborX >= source.width ||
                    neighborY < 0 || neighborY >= source.height) continue;
                const index = (neighborY * source.width + neighborX) * 4;
                matched = [0, 1, 2].every((offset) =>
                  Math.abs(pixels[(y * source.width + x) * 4 + offset] -
                    reference[index + offset]) <= 8
                );
              }
            }
            if (matched) matches++;
          }
        }
        return matches / (source.width * source.height);
      };
      return {
        similarity: Math.min(
          coverage(visiblePixels, exportedPixels),
          coverage(exportedPixels, visiblePixels),
        ),
      };
    } finally {
      URL.revokeObjectURL(url);
    }
  }, svgText);
}

async function comparePngToCanvas(page: Page, pngBase64: string): Promise<number> {
  return page.evaluate(async (encoded) => {
    const image = new Image();
    image.src = `data:image/png;base64,${encoded}`;
    await image.decode();
    const canvas = document.querySelector('canvas[data-active-renderer="true"]');
    if (!(canvas instanceof HTMLCanvasElement) ||
        image.width !== canvas.width || image.height !== canvas.height) return 0;
    const reference = document.createElement('canvas');
    reference.width = image.width;
    reference.height = image.height;
    const referenceContext = reference.getContext('2d');
    if (!referenceContext) return 0;
    const visibleImage = new Image();
    visibleImage.src = canvas.toDataURL();
    await visibleImage.decode();
    const visible = document.createElement('canvas');
    visible.width = canvas.width;
    visible.height = canvas.height;
    const visibleContext = visible.getContext('2d');
    if (!visibleContext) return 0;
    referenceContext.drawImage(image, 0, 0);
    visibleContext.drawImage(visibleImage, 0, 0);
    const expected = referenceContext.getImageData(0, 0, image.width, image.height).data;
    const actual = visibleContext.getImageData(0, 0, canvas.width, canvas.height).data;
    const coverage = (pixels: Uint8ClampedArray, target: Uint8ClampedArray) => {
      let matches = 0;
      const rasterAlignmentTolerance = 2;
      for (let y = 0; y < image.height; y++) {
        for (let x = 0; x < image.width; x++) {
          let matched = false;
          for (let dy = -rasterAlignmentTolerance;
            dy <= rasterAlignmentTolerance && !matched; dy++) {
            for (let dx = -rasterAlignmentTolerance;
              dx <= rasterAlignmentTolerance && !matched; dx++) {
              const targetX = x + dx;
              const targetY = y + dy;
              if (targetX < 0 || targetX >= image.width ||
                  targetY < 0 || targetY >= image.height) continue;
              const sourceIndex = (y * image.width + x) * 4;
              const targetIndex = (targetY * image.width + targetX) * 4;
              matched = [0, 1, 2].every((offset) =>
                Math.abs(pixels[sourceIndex + offset] - target[targetIndex + offset]) <= 8
              );
            }
          }
          if (matched) matches++;
        }
      }
      return matches / (image.width * image.height);
    };
    return Math.min(coverage(expected, actual), coverage(actual, expected));
  }, pngBase64);
}

test.describe('Figure exports', () => {
  test('PNG export matches the active canvas', async ({ page, explorer }) => {
    let similarity = 0;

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
      similarity = await comparePngToCanvas(page, png.toString('base64'));
    });

    await test.step('Then the downloaded image preserves the visible geometry', async () => {
      expect(similarity, `PNG similarity was ${Math.round(similarity * 100)}%`)
        .toBeGreaterThan(0.9);
    });
  });

  test('P1 SVG export remains consistent with the displayed patch', async ({
    page,
    explorer,
  }) => {
    let similarity = 0;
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
      const comparison = await compareSvgToCanvas(page, svg);
      similarity = comparison.similarity;
    });

    await test.step('Then the export retains the visible Penrose geometry', async () => {
      expect(similarity, `P1 SVG similarity was ${Math.round(similarity * 100)}%`).toBeGreaterThan(0.9);
    });
  });
});
