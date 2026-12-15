import { test, expect } from './fixtures';

test.describe('Proof Scope source navigation', () => {
  test('the source viewer returns to the same Penrose proof context', async ({ page }) => {
    await test.step('Given a reader is viewing the Penrose P2 proof for Figure 3.2', async () => {
      await page.goto('/book-1/proof?tiling=penrose&penroseType=P2&figure=3.2');
      await expect(page.getByRole('heading', { name: 'What is proved?' })).toBeVisible();
      await expect(page.getByLabel('Tiling', { exact: true })).toHaveValue('penrose');
      await expect(page.getByRole('link', { name: 'Open Figure 3.2 in Explore' })).toBeVisible();
    });

    await test.step('When the reader opens a cited Lean theorem and returns', async () => {
      await page.getByRole('link', {
        name: 'Lean theorem: p2_finite_levels_cover',
        exact: true,
      }).click();
      await expect(page.locator('.lean-source-line.is-highlighted').first()).toBeVisible();
      await page.getByRole('link', { name: 'Back to Proof Scope' }).click();
    });

    await test.step('Then the same figure and proof settings are restored', async () => {
      await expect(page).toHaveURL(/\/book-1\/proof/);
      await expect.poll(() => new URL(page.url()).searchParams.get('tiling')).toBe('penrose');
      await expect.poll(() => new URL(page.url()).searchParams.get('penroseType')).toBe('P2');
      await expect.poll(() => new URL(page.url()).searchParams.get('figure')).toBe('3.2');
      await expect(page.getByLabel('Tiling', { exact: true })).toHaveValue('penrose');
    });
  });
});
