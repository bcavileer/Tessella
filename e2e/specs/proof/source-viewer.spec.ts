import { expect, test } from '../../fixtures';

test.describe('Lean source viewer and proof browser', { tag: ['@proof'] }, () => {
  test('filters a theorem on /proofs, opens its source, and returns', async ({
    page,
  }) => {
    await page.setViewportSize({ width: 375, height: 812 });
    await page.goto('/proofs');
    await expect(page.getByRole('heading', { name: 'Proofs', level: 1 })).toBeVisible();

    const theoremName = 'truncatedTrihexagonal_affine_composition_relations';
    await page.getByRole('searchbox', { name: 'Filter theorems' }).fill(theoremName);
    await expect(page.getByRole('link', { name: theoremName })).toBeVisible();
    await expect.poll(() => page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(375);

    await page.getByRole('link', { name: theoremName }).click();
    await expect(page.getByRole('list', { name: /Lean source for Tessella\/Proofs\/Tilings\/Periodic\/PointGroup\.lean/ })).toBeVisible();
    await expect(page.locator('.lean-source-line.is-highlighted').first()).toBeVisible();

    await page.getByRole('link', { name: 'Back to proofs' }).click();
    await expect(page).toHaveURL(/\/proofs$/);
    await expect(page.getByRole('heading', { name: 'Proofs', level: 1 })).toBeVisible();
  });

  test('returns from a Lean theorem opened in the workbench to the workbench with its settings', async ({
    page,
  }) => {
    await page.goto('/books/aperiodic/instruments/workbench?tiling=penrose&penroseType=P2');
    await page.getByRole('button', { name: 'About this tiling' }).click();
    await page.getByRole('link', { name: 'Lean theorem: p2_finite_levels_cover' }).click();
    await expect(page.locator('.lean-source-line.is-highlighted').first()).toBeVisible();

    await page.getByRole('link', { name: 'Back to instrument' }).click();
    await expect(page).toHaveURL(/\/books\/aperiodic\/instruments\/workbench/);
    expect(new URL(page.url()).searchParams.get('penroseType')).toBe('P2');
  });

  test('preserves hash colours and trailing query settings in chapter return links', async ({
    page,
  }) => {
    const renderStyle = encodeURIComponent(
      JSON.stringify({ gridColor: '#123456', groutColor: '#abcdef' }),
    );
    const returnTo = `/books/periodic/chapters/symmetry-in-colour?tiling=triangular&book=periodic&figure=symmetry-in-colour&renderStyle=${renderStyle}&rotation=33`;
    const sourceSearch = new URLSearchParams({
      theorem: 'triangular_point_group_action',
      returnTo,
    });

    await page.goto(`/source/Tessella.Proofs.Tilings.Periodic.PointGroup?${sourceSearch}`);
    await expect(page.getByRole('list', { name: /Lean source for/ })).toBeVisible();
    await expect(page.getByRole('link', { name: 'Back to chapter' })).toHaveAttribute(
      'href',
      returnTo,
    );

    // Roving tabIndex keeps exactly one tab stop in the source list and zero empty-name buttons.
    await expect(page.locator('.lean-source [tabindex="0"]')).toHaveCount(1);
    const blankInteractiveCount = await page.locator('.lean-token-interactive').evaluateAll(
      (elements) => elements.filter((el) => (el.textContent ?? '').trim().length === 0).length,
    );
    expect(blankInteractiveCount).toBe(0);

    // Clicking a token inside the highlighted scrolled theorem keeps the sticky inspector visible
    // without shifting the clicked line.
    const highlightedToken = page
      .locator('.lean-source-line.is-highlighted .lean-token-interactive')
      .first();
    const beforeY = (await highlightedToken.boundingBox())!.y;
    await highlightedToken.click();
    const inspector = page.getByRole('region', { name: 'Lean token inspector' });
    await expect(inspector).toBeVisible();
    await expect(inspector).toBeInViewport();
    const afterY = (await highlightedToken.boundingBox())!.y;
    expect(Math.abs(afterY - beforeY)).toBeLessThan(2);

    await page.getByRole('button', { name: 'Close inspector' }).click();
    await expect(inspector).not.toBeVisible();
  });
});
