import { expect, test } from '../../fixtures';

test.describe('Tiling Workbench view', { tag: ['@workbench'] }, () => {
  for (const variant of ['P2', 'P3'] as const) {
    test(`${variant} zoom keeps the overlapping pattern continuous`, { tag: ['@smoke'] }, async ({
      page,
      workbench,
    }) => {
      const renderStyle = encodeURIComponent(
        JSON.stringify({
          groutColor: '#f9fafb',
          groutWidth: 0,
          gridVisible: false,
          gridColor: '#6b7280',
          gridWidth: 0.75,
        }),
      );
      await workbench.goto(
        `?tiling=penrose&penroseType=${variant}&iterations=4&zoom=1&renderStyle=${renderStyle}`,
      );
      await expect.poll(() => workbench.canvasCoverage()).toBeGreaterThan(0.5);

      const before = await workbench.canvasDataUrl();
      const zoom = page.getByRole('slider', { name: 'Zoom Level', exact: true });
      const previousZoom = Number(await zoom.getAttribute('aria-valuenow'));

      await zoom.focus();
      await page.keyboard.press('ArrowRight');

      await expect
        .poll(async () => Number(await zoom.getAttribute('aria-valuenow')))
        .toBeGreaterThan(previousZoom);
      await expect.poll(() => workbench.canvasDataUrl()).not.toBe(before);

      const currentZoom = Number(await zoom.getAttribute('aria-valuenow'));
      const overlap = await workbench.compareZoomOverlap(before, currentZoom / previousZoom);
      expect(overlap).toBeGreaterThan(0.9);
      await expect.poll(() => workbench.canvasCoverage()).toBeGreaterThan(0.5);
    });
  }

  test('shared permalink restores the tiling view without copying preferences or figure context', async ({
    page,
    context,
    publication,
    workbench,
  }) => {
    await context.grantPermissions(['clipboard-read', 'clipboard-write']);

    await workbench.goto(
      '?tiling=hexagonal&zoom=1.5&panX=42&panY=-17&colorScheme=sunset&renderer=webgl2&figure=the-360-rule',
    );
    await publication.themeSelect.selectOption('light');
    await expect.poll(() => new URL(page.url()).searchParams.has('renderer')).toBe(false);

    await page.getByRole('button', { name: 'Copy Link', exact: true }).click();
    const copied = await page.evaluate(() => navigator.clipboard.readText());
    const copiedUrl = new URL(copied);
    expect(copiedUrl.searchParams.get('panX')).toBe('42');
    expect(copiedUrl.searchParams.get('panY')).toBe('-17');
    expect(copiedUrl.searchParams.get('colorScheme')).toBe('sunset');
    expect(copiedUrl.searchParams.has('theme')).toBe(false);
    expect(copiedUrl.searchParams.has('renderer')).toBe(false);
    expect(copiedUrl.searchParams.has('book')).toBe(false);
    expect(copiedUrl.searchParams.has('figure')).toBe(false);
    expect(new URL(page.url()).searchParams.get('book')).toBe('periodic');
    expect(new URL(page.url()).searchParams.get('figure')).toBe('the-360-rule');

    await page.goto(copied);
    await expect(page).toHaveURL(/\/instruments\/tiling-workbench\?/);
    await expect(page.getByRole('combobox', { name: /^Pattern: Hexagonal Tiling$/ })).toBeVisible();
    await expect(publication.themeSelect).toHaveValue('light');
    await expect(page.getByRole('slider', { name: 'Zoom Level', exact: true })).toHaveAttribute(
      'aria-valuenow',
      '1.5',
    );
    await expect(page).toHaveURL(/[?&]panX=42(?:&|$)/);
    await expect(page).toHaveURL(/[?&]panY=-17(?:&|$)/);
    await expect(page).toHaveURL(/[?&]colorScheme=sunset(?:&|$)/);
    await expect.poll(() => workbench.canvasCoverage()).toBeGreaterThan(0.5);
  });
});
