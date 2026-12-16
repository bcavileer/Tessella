import { expect, test } from '../../fixtures';

test.describe('Book I navigation', { tag: ['@book'] }, () => {
  test('navigates from the book index through Chapters, Explore, and Proof Scope', { tag: ['@smoke'] }, async ({
    page,
    publication,
  }) => {
    await publication.gotoIndex();
    await expect(page.getByRole('region', { name: 'Available books' })).toBeVisible();

    await publication.openBookFromIndex(/Book I\s+The Euclidean Plane/);
    await expect(page).toHaveURL(/\/book-1$/);
    await expect(page.getByRole('heading', { name: 'Book I: The Euclidean Plane' })).toBeVisible();
    await expect(publication.lenses.getByRole('link', { name: 'Chapters' })).toHaveAttribute(
      'aria-current',
      'page',
    );

    await publication.selectLens('Explore');
    await expect(page).toHaveURL(/\/book-1\/explore/);
    await expect(page.locator('canvas[data-active-renderer="true"]')).toBeVisible();

    await publication.selectLens('Proof Scope');
    await expect(page).toHaveURL(/\/book-1\/proof/);
    await expect(page.getByRole('heading', { name: 'What is proved?' })).toBeVisible();
    await expect(publication.lenses.getByRole('link', { name: 'Proof Scope' })).toHaveAttribute(
      'aria-current',
      'page',
    );
  });

  test('a Part page introduces its own topic', async ({ page, publication }) => {
    await publication.gotoPart(3);
    await expect(page.getByText(/^Some tilings are perfectly ordered yet never repeat/)).toBeVisible();
  });

  test('a chapter states its idea before placing the figure inside the argument', async ({
    page,
    chapter,
  }) => {
    await chapter.goto('1.1');
    await expect(chapter.figure).toBeVisible();
    const order = await page.locator('article > *').evaluateAll((nodes) =>
      nodes.map((node) => node.tagName.toLowerCase()),
    );
    expect(order.slice(0, 3)).toEqual(['p', 'p', 'figure']);

    await page.getByText('How to read this').click();
    await expect(
      page.getByText('A proof that the visible frame is covered exactly once, with no gaps or overlaps.'),
    ).toBeVisible();
  });

  test('prose-only chapters link to unscoped General Proof Scope', async ({ chapter }) => {
    await chapter.goto('5.5');
    const link = chapter.proofBoundary.getByRole('link', { name: 'General Proof Scope', exact: true });
    await expect(link).toHaveAttribute('href', '/book-1/proof');
  });

  test('an upcoming chapter displays an upcoming notice and links to the next authored chapter', async ({
    page,
    chapter,
  }) => {
    await chapter.goto('4.1');
    await expect(page.getByRole('note')).toHaveText(/^What changes when Conway’s Game of Life/);
    await expect(page.getByRole('group', { name: /Interactive figure/ })).toHaveCount(0);
    await expect(page.getByRole('heading', { name: 'Proof boundary' })).toHaveCount(0);

    const status = page.getByRole('region', { name: 'Upcoming chapter' });
    await status.getByRole('link', { name: 'Continue reading: 5.1 What a proof checker does' }).click();
    await expect(page).toHaveURL(/\/book-1\/chapter\/5\.1$/);
  });
});
