import { expect, test } from '../../fixtures';

test.describe('Lean source viewer and proof browser', { tag: ['@proof'] }, () => {
  test('filters Lean modules on /proofs, opens a module source, and returns', async ({
    page,
  }) => {
    await page.goto('/proofs');
    await expect(page.getByRole('heading', { name: 'Proofs', level: 1 })).toBeVisible();

    await page.getByRole('searchbox', { name: 'Filter modules' }).fill('Coverage');
    await page.getByRole('link', { name: /Coverage TessellaProofs\/Penrose\/Coverage\.lean/ }).click();
    await expect(page.getByRole('list', { name: /Lean source for TessellaProofs\/Penrose\/Coverage\.lean/ })).toBeVisible();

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

    await page.goto(`/source/TessellaProofs.Periodic.PointGroup?${sourceSearch}`);
    await expect(page.getByRole('list', { name: /Lean source for/ })).toBeVisible();
    await expect(page.getByRole('link', { name: 'Back to chapter' })).toHaveAttribute(
      'href',
      returnTo,
    );
  });
});
