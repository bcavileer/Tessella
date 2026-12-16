import { expect, test } from '../fixtures';
import {
  hasCanvasColorVariation,
  sampleCanvasOpaqueCoverage,
} from '../fixtures/canvas-helpers';

test.describe('Rendering runtime invariants', { tag: ['@runtime'] }, () => {
  test.use({ rendererPreference: null });

  test('refuses an oversized periodic request with a visible error and no uncaught exception', async ({
    page,
  }) => {
    const pageErrors: string[] = [];
    page.on('pageerror', (error) => pageErrors.push(error.message));
    await page.setViewportSize({ width: 2000, height: 1200 });

    await page.goto('/instruments/tiling-workbench?book=periodic&tiling=hexagonal&zoom=0.1&tileSize=10&hexOrientation=flat');

    await expect(page.getByRole('alert')).toContainText(
      'periodic request is invalid or exceeds resource limits',
    );
    expect(pageErrors).toEqual([]);
  });

  test('shows a Canvas preview while WebGPU startup is stalled, then hands off', async ({
    page,
  }) => {
    await page.addInitScript(() => {
      Object.defineProperty(navigator, 'gpu', {
        value: {
          requestAdapter: async () =>
            new Promise((resolve) => {
              window.setTimeout(() => resolve(null), 1500);
            }),
        },
      });
    });

    await page.goto('/instruments/tiling-workbench?book=periodic&tiling=square', { waitUntil: 'domcontentloaded' });

    const canvas = page.locator('canvas[data-active-renderer="true"]:not([aria-hidden])');
    await expect.poll(() => sampleCanvasOpaqueCoverage(canvas)).toBeGreaterThan(0.5);
    await expect(
      page.locator('canvas[aria-hidden="true"][data-active-renderer="true"]'),
    ).toBeAttached({ timeout: 10_000 });
  });

  test('falls back to Canvas when an active WebGL2 context is lost', async ({ page }) => {
    await page.addInitScript(() => {
      localStorage.setItem('tessella.renderer.v1', 'webgl2');
      Object.defineProperty(navigator, 'gpu', {
        value: { requestAdapter: async () => null },
      });
    });

    await page.goto('/instruments/tiling-workbench?book=periodic&tiling=square', { waitUntil: 'domcontentloaded' });
    const webglCanvas = page.locator('canvas[aria-hidden="true"][data-active-renderer="true"]');
    await expect(webglCanvas).toBeAttached({ timeout: 10_000 });

    const contextLost = await webglCanvas.evaluate((element) => {
      const context = (element as HTMLCanvasElement).getContext('webgl2');
      const extension = context?.getExtension('WEBGL_lose_context');
      extension?.loseContext();
      return Boolean(extension);
    });
    expect(contextLost).toBe(true);

    const canvas = page.locator('canvas[data-active-renderer="true"]:not([aria-hidden])');
    await expect(canvas).toBeAttached();
    await expect(page.getByRole('status').filter({ hasText: 'CANVAS fallback' })).toBeVisible();
    await expect.poll(() => hasCanvasColorVariation(canvas)).toBe(true);
  });
});
