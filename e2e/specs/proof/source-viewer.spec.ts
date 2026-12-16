import { expect, test } from '../../fixtures';

test.describe('Lean source viewer and Proof Scope', { tag: ['@proof'] }, () => {
  test('returns from a highlighted Lean theorem to the same Penrose Proof Scope context', async ({
    page,
  }) => {
    await page.goto('/book-1/proof?tiling=penrose&penroseType=P2&figure=3.2');
    await expect(page.getByRole('heading', { name: 'What is proved?' })).toBeVisible();
    await expect(page.getByLabel('Tiling', { exact: true })).toHaveValue('penrose');
    await expect(page.getByRole('link', { name: 'Open Figure 3.2 in Explore' })).toBeVisible();

    await page
      .getByRole('link', { name: 'Lean theorem: p2_finite_levels_cover', exact: true })
      .click();
    await expect(page.locator('.lean-source-line.is-highlighted').first()).toBeVisible();

    await page.getByRole('link', { name: 'Back to Proof Scope' }).click();
    await expect(page).toHaveURL(/\/book-1\/proof/);
    await expect.poll(() => new URL(page.url()).searchParams.get('tiling')).toBe('penrose');
    await expect.poll(() => new URL(page.url()).searchParams.get('penroseType')).toBe('P2');
    await expect.poll(() => new URL(page.url()).searchParams.get('figure')).toBe('3.2');
    await expect(page.getByLabel('Tiling', { exact: true })).toHaveValue('penrose');
  });

  test('preserves hash colours and trailing query settings in chapter return links', async ({
    page,
  }) => {
    const renderStyle = encodeURIComponent(
      JSON.stringify({ gridColor: '#123456', groutColor: '#abcdef' }),
    );
    const returnTo = `/book-1/chapter/1.7?tiling=triangular&figure=1.7&renderStyle=${renderStyle}&rotation=33`;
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
