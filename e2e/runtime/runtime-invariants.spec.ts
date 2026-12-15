import { expect, test } from '@playwright/test';

test.describe('Rendering runtime invariants', () => {
  test('refuses an oversized periodic request with a visible error', async ({ page }) => {
    const pageErrors: string[] = [];
    page.on('pageerror', (error) => pageErrors.push(error.message));
    await page.setViewportSize({ width: 2000, height: 1200 });

    await page.goto(
      '/book-1/explore?tiling=hexagonal&zoom=0.1&tileSize=10&hexOrientation=flat',
    );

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
          requestAdapter: async () => new Promise((resolve) => {
            window.setTimeout(() => resolve(null), 1500);
          }),
        },
      });
    });

    await page.goto('/book-1/explore?tiling=square', { waitUntil: 'domcontentloaded' });

    const canvas = page.locator(
      'canvas[data-active-renderer="true"]:not([aria-hidden])',
    );
    await expect.poll(() => canvas.evaluate((element) => {
      const current = element as HTMLCanvasElement;
      const context = current.getContext('2d');
      if (!context) return 0;
      const pixels = context.getImageData(0, 0, current.width, current.height).data;
      let nonTransparent = 0;
      let total = 0;
      for (let index = 3; index < pixels.length; index += 4 * 97) {
        total++;
        if (pixels[index] === 255) nonTransparent++;
      }
      return total === 0 ? 0 : nonTransparent / total;
    })).toBeGreaterThan(0.5);
    await expect(page.locator(
      'canvas[aria-hidden="true"][data-active-renderer="true"]',
    )).toBeAttached({ timeout: 10_000 });
  });

  test('falls back to Canvas when an active WebGL context is lost', async ({ page }) => {
    await page.addInitScript(() => {
      localStorage.setItem('tessella.renderer.v1', 'webgl2');
      Object.defineProperty(navigator, 'gpu', {
        value: { requestAdapter: async () => null },
      });
    });

    await page.goto('/book-1/explore?tiling=square', { waitUntil: 'domcontentloaded' });
    const webglCanvas = page.locator(
      'canvas[aria-hidden="true"][data-active-renderer="true"]',
    );
    await expect(webglCanvas).toBeAttached({ timeout: 10_000 });
    const contextLost = await webglCanvas.evaluate((element) => {
      const context = (element as HTMLCanvasElement).getContext('webgl2');
      const extension = context?.getExtension('WEBGL_lose_context');
      extension?.loseContext();
      return Boolean(extension);
    });
    expect(contextLost).toBe(true);

    await expect(page.locator(
      'canvas[data-active-renderer="true"]:not([aria-hidden])',
    )).toBeAttached();
    await expect(page.getByRole('status').filter({ hasText: 'CANVAS fallback' }))
      .toBeVisible();
  });

  test('rejects cross-origin and malformed performance reports', async ({
    request,
    baseURL,
  }) => {
    if (!baseURL) throw new Error('Playwright baseURL is required for runtime checks.');
    const endpoint = new URL('/__tessella_perf', baseURL);

    const crossOrigin = await request.post(endpoint.href, {
      headers: {
        origin: 'https://other.invalid',
        'sec-fetch-site': 'cross-site',
        'content-type': 'application/json',
      },
      data: '{}',
    });
    const malformed = await request.post(endpoint.href, {
      headers: {
        origin: endpoint.origin,
        'sec-fetch-site': 'same-origin',
        'content-type': 'application/json',
      },
      data: '{"schema":1,"kind":"tessella-interactive-performance","events":[]}',
    });

    expect(crossOrigin.status()).toBe(403);
    expect(malformed.status()).toBe(400);
  });
});
