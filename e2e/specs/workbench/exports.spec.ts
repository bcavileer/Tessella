import { readFile } from 'node:fs/promises';
import { expect, test } from '../../fixtures';
import { inspectPng, pngMatchesActiveCanvas } from '../../fixtures/canvas-helpers';

test.describe('Workbench image exports', { tag: ['@workbench'] }, () => {
  test('Canvas PNG export matches the active canvas pixels exactly', async ({ page, workbench }) => {
    await workbench.goto('?tiling=hexagonal');
    await expect.poll(() => workbench.canvasCoverage()).toBeGreaterThan(0.5);

    const pngPath = await workbench.downloadCurrentCanvas('PNG');
    const png = await readFile(pngPath);
    expect(await pngMatchesActiveCanvas(page, png.toString('base64'))).toBe(true);
  });

  test('WebGL2 PNG export renders a nonblank current view', async ({ page, workbench }) => {
    await workbench.goto('?tiling=hexagonal');
    await page.getByRole('button', { name: 'Diagnostics' }).click();
    await page.getByLabel('Renderer', { exact: true }).selectOption('webgl2');
    const webglCanvas = page.locator('canvas[data-active-renderer="true"][aria-hidden="true"]');
    await expect(webglCanvas).toBeAttached();
    await page.keyboard.press('Escape');

    const canvasSize = await webglCanvas.evaluate((element) => {
      const canvas = element as HTMLCanvasElement;
      return { width: canvas.width, height: canvas.height };
    });

    const pngPath = await workbench.downloadCurrentCanvas('PNG');
    const png = await readFile(pngPath);
    const exported = await inspectPng(page, png.toString('base64'));
    expect(exported).toMatchObject({ ...canvasSize, hasVisibleVariation: true });
  });

  test('Penrose P1 SVG export preserves vector polygons, styling, and rotation', async ({
    page,
    workbench,
  }) => {
    const renderStyle = encodeURIComponent(
      JSON.stringify({
        groutColor: '#14213d',
        groutWidth: 0.1,
        gridVisible: true,
        gridColor: '#fca311',
        gridWidth: 1.25,
      }),
    );

    await workbench.goto(
      `?tiling=penrose&penroseType=P1&iterations=4&tileSize=41&rotation=15&colorScheme=sunset&renderStyle=${renderStyle}`,
    );
    await expect.poll(() => workbench.canvasCoverage()).toBeGreaterThan(0.5);

    const svgPath = await workbench.downloadCurrentCanvas('SVG');
    const svg = await readFile(svgPath, 'utf8');
    const summary = await page.evaluate((text) => {
      const doc = new DOMParser().parseFromString(text, 'image/svg+xml');
      const root = doc.documentElement;
      const viewBox = root.getAttribute('viewBox')?.split(/\s+/).map(Number);
      const transform = root.querySelector('g')?.getAttribute('transform') ?? '';
      const rotation = transform.match(/rotate\(([-+\d.eE]+)\)/);
      return {
        isSvg: root.localName === 'svg' && !doc.querySelector('parsererror'),
        hasViewBox: Boolean(viewBox && viewBox.length === 4 && viewBox[2] > 0 && viewBox[3] > 0),
        polygonCount: root.querySelectorAll('polygon[points]').length,
        hasGroutColor: Boolean(root.querySelector('rect[fill="#14213d"]')),
        hasGridColor: Boolean(root.querySelector('polygon[stroke="#fca311"]')),
        hasEmbeddedRaster: root.querySelector('image') !== null,
        rotationDegrees: rotation ? Number(rotation[1]) : null,
      };
    }, svg);

    expect(summary).toMatchObject({
      isSvg: true,
      hasViewBox: true,
      hasGroutColor: true,
      hasGridColor: true,
      hasEmbeddedRaster: false,
      rotationDegrees: 15,
    });
    expect(summary.polygonCount).toBeGreaterThan(0);
  });
});
