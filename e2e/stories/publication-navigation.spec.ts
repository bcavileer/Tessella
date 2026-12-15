import { test, expect } from './fixtures';

test.describe('Publication navigation', () => {
  test('a reader moves from the book index through the Book I lenses', async ({
    page,
    publication,
  }) => {
    await test.step('Given the reader is at the book index', async () => {
      await publication.gotoIndex();
      await expect(page.getByRole('region', { name: 'Available books' })).toBeVisible();
    });

    await test.step('When they open Book I', async () => {
      await publication.openBookFromIndex(/Book I\s+The Euclidean Plane/);
    });

    await test.step('Then the Chapters lens is shown', async () => {
      await expect(page).toHaveURL(/\/book-1$/);
      await expect(page.getByRole('heading', { name: 'Book I: The Euclidean Plane' })).toBeVisible();
      await expect(publication.lenses.getByRole('link', { name: 'Chapters' })).toHaveAttribute(
        'aria-current',
        'page',
      );
    });

    await test.step('When they open Explore and then Proof Scope', async () => {
      await publication.selectLens('Explore');
      await expect(page).toHaveURL(/\/book-1\/explore/);
      await expect(page.locator('canvas[data-active-renderer="true"]')).toBeVisible();
      await publication.selectLens('Proof Scope');
    });

    await test.step('Then the Proof Scope lens is active', async () => {
      await expect(page).toHaveURL(/\/book-1\/proof/);
      await expect(page.getByRole('heading', { name: 'What is proved?' })).toBeVisible();
      await expect(publication.lenses.getByRole('link', { name: 'Proof Scope' })).toHaveAttribute(
        'aria-current',
        'page',
      );
    });
  });

  test('a reader can open a chapter figure, adjust it, and reset it', async ({
    page,
    explorer,
  }) => {
    await test.step('Given the reader selects a chapter from its Part', async () => {
      await page.goto('/book-1');
      await page.getByRole('link', { name: 'Order without repetition', exact: true }).click();
      await expect(page).toHaveURL(/\/book-1\/part\/3$/);
      await page.getByRole('link', { name: /3\.2 Growing by subdivision/ }).click();
      await expect(page).toHaveURL(/\/book-1\/chapter\/3\.2/);
      await expect(page.getByRole('heading', { name: '3.2 Growing by subdivision' })).toBeVisible();
    });

    await test.step('When the reader changes the figure controls', async () => {
      await expect(page.getByText(
        'Raise the detail level, then compare the rhombi with the kites and darts.',
      )).toBeVisible();
      const penroseType = page.getByRole('combobox', { name: 'Penrose Type' });
      await penroseType.click();
      await page.getByRole('option', { name: /^P2/ }).click();
      await expect(penroseType).toContainText('P2');
      await expect.poll(() => explorer.canvasCoverage()).toBeGreaterThan(0.5);
    });

    await test.step('Then reset restores the pinned figure and lens links retain live state', async () => {
      const explore = page.getByRole('link', { name: 'Open in Explore' });
      const proof = page.getByRole('link', { name: 'Inspect Proof Scope' });
      for (const link of [explore, proof]) {
        const url = new URL(await link.getAttribute('href') ?? '', page.url());
        expect(url.searchParams.get('figure')).toBe('3.2');
        expect(url.searchParams.get('penroseType')).toBe('P2');
      }

      await page.getByRole('button', { name: 'Reset to figure' }).click();
      await expect(page.getByRole('combobox', { name: 'Penrose Type' })).toContainText('P3');
      await explore.click();
      await expect(page).toHaveURL(/\/book-1\/explore/);
      expect(new URL(page.url()).searchParams.get('figure')).toBe('3.2');
      await expect.poll(() => explorer.canvasCoverage()).toBeGreaterThan(0.5);
    });
  });
});
