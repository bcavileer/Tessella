import { test, expect } from './fixtures';

test.describe('Explore a tiling', () => {
  test('selecting a Penrose variant produces a valid, shareable view', async ({
    page,
    explorer,
  }) => {
    await test.step('Given the reader opens the Explorer', async () => {
      await explorer.goto();
      await expect.poll(() => explorer.canvasCoverage()).toBeGreaterThan(0.5);
    });

    await test.step('When they select Penrose P2', async () => {
      await explorer.selectPattern('Penrose Tiling');
      await explorer.selectPenroseType('P2');
    });

    await test.step('Then the selected pattern renders and is represented in the permalink', async () => {
      await expect.poll(() => explorer.canvasCoverage()).toBeGreaterThan(0.5);
      await expect.poll(() => new URL(page.url()).searchParams.get('tiling')).toBe('penrose');
      await expect.poll(() => new URL(page.url()).searchParams.get('penroseType')).toBe('P2');
    });
  });

  for (const variant of ['P2', 'P3'] as const) {
    test(`${variant} zoom keeps the overlapping pattern continuous`, async ({ page, explorer }) => {
      await test.step(`Given a rendered Penrose ${variant} view`, async () => {
        const renderStyle = encodeURIComponent(JSON.stringify({
          groutColor: '#f9fafb',
          groutWidth: 0,
          gridVisible: false,
          gridColor: '#6b7280',
          gridWidth: 0.75,
        }));
        await explorer.goto(
          `?tiling=penrose&penroseType=${variant}&iterations=4&zoom=1&renderStyle=${renderStyle}`,
        );
        await expect.poll(() => explorer.canvasCoverage()).toBeGreaterThan(0.5);
      });

      const before = await explorer.canvasDataUrl();
      const zoom = page.getByRole('slider', { name: 'Zoom Level', exact: true });
      const previousZoom = Number(await zoom.getAttribute('aria-valuenow'));

      await test.step('When the reader zooms in one step', async () => {
        await zoom.focus();
        await page.keyboard.press('ArrowRight');
      });

      await test.step('Then the view changes without replacing the visible pattern', async () => {
        await expect.poll(async () => Number(await zoom.getAttribute('aria-valuenow')))
          .toBeGreaterThan(previousZoom);
        await expect.poll(() => explorer.canvasDataUrl()).not.toBe(before);
        const currentZoom = Number(await zoom.getAttribute('aria-valuenow'));
        const overlap = await explorer.compareZoomOverlap(before, currentZoom / previousZoom);
        expect(overlap).toBeGreaterThan(0.9);
        await expect.poll(() => explorer.canvasCoverage()).toBeGreaterThan(0.5);
      });
    });
  }

  test('a shared permalink restores the view without theme or renderer preferences', async ({
    page,
    context,
    explorer,
  }) => {
    await context.grantPermissions(['clipboard-read', 'clipboard-write']);

    await test.step('Given a configured view with independent local preferences', async () => {
      await explorer.goto(
        '?tiling=hexagonal&zoom=1.5&panX=42&panY=-17&colorScheme=sunset&renderer=webgl2',
      );
      await page.getByRole('combobox', { name: 'Theme', exact: true }).selectOption('light');
      await expect.poll(() => new URL(page.url()).searchParams.has('renderer')).toBe(false);
    });

    await test.step('When the reader copies and opens the permalink', async () => {
      await page.getByRole('button', { name: 'Copy Link', exact: true }).click();
      const copied = await page.evaluate(() => navigator.clipboard.readText());
      const copiedUrl = new URL(copied);
      expect(copiedUrl.searchParams.has('theme')).toBe(false);
      expect(copiedUrl.searchParams.has('renderer')).toBe(false);
      await page.goto(copied);
    });

    await test.step('Then the view returns while local preferences stay local', async () => {
      await expect(page).toHaveURL(/\/book-1\/explore/);
      await expect(page.getByRole('combobox', { name: /^Pattern: Hexagonal Tiling$/ })).toBeVisible();
      await expect(page.getByRole('combobox', { name: 'Theme', exact: true })).toHaveValue('light');
      await expect(page.getByRole('slider', { name: 'Zoom Level', exact: true })).toHaveAttribute(
        'aria-valuenow',
        '1.5',
      );
      await expect.poll(() => explorer.canvasCoverage()).toBeGreaterThan(0.5);
    });
  });
});
