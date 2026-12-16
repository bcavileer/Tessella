import { expect, test } from '../../fixtures';

test.describe('Book I navigation', { tag: ['@book'] }, () => {
  test('navigates from the book index to a book', { tag: ['@smoke'] }, async ({
    page,
    publication,
  }) => {
    await publication.gotoIndex();
    await expect(page.getByRole('region', { name: 'Available books' })).toBeVisible();

    await publication.openBookFromIndex(/Book I\s+Periodic Tilings & Symmetry/);
    await expect(page).toHaveURL(/\/books\/periodic$/);
    await expect(page.getByRole('heading', { name: 'Book I: Periodic Tilings & Symmetry' })).toBeVisible();
  });

  test('a Part page introduces its own topic', async ({ page, publication }) => {
    await publication.gotoPart('aperiodic', 'subdivision-and-matching-rules');
    await expect(page.getByText(/^Regular pentagons leave awkward gaps/)).toBeVisible();
  });

  test('a chapter states its idea before placing the figure inside the argument', async ({
    page,
    chapter,
  }) => {
    await chapter.goto('periodic', 'moves-that-change-nothing');
    await expect(chapter.figure).toBeVisible();
    const order = await page.locator('article > *').evaluateAll((nodes) =>
      nodes.map((node) => node.tagName.toLowerCase()),
    );
    expect(order.slice(0, 3)).toEqual(['p', 'p', 'figure']);

    await page.getByText('Terms', { exact: true }).click();
    await expect(
      page.getByText('Theorem about the exact mathematical definition, without floating point.'),
    ).toBeVisible();
  });

  test('cross-series chapter links lead to the shared proof book and render its math and citation', async ({
    page,
    chapter,
  }) => {
    await chapter.goto('aperiodic', 'slicing-a-higher-dimensional-grid');
    await page.getByRole('link', { name: 'the exact-number model' }).click();
    await expect(page).toHaveURL(/\/books\/proof-and-verification\/chapters\/exact-numbers$/);
    await expect(page.locator('.katex-html').first()).toBeVisible();
    await expect(page.getByRole('link', { name: 'Source 1' }))
      .toHaveAttribute('href', '#source-BEENKER_1982');
  });

  test('chapter proof boundaries link to the theorem ledger', async ({ page, chapter }) => {
    await chapter.goto('aperiodic', 'still-unsolved');
    const link = chapter.proofBoundary.getByRole('link', { name: 'All proofs', exact: true });
    await expect(link).toHaveAttribute('href', '/proofs');
    await link.click();
    await expect(page).toHaveURL(/\/proofs$/);
    await expect(page.getByRole('heading', { name: 'Proofs', level: 1 })).toBeVisible();
  });

  test('an upcoming chapter displays an upcoming notice and links to the next authored chapter', async ({
    page,
    chapter,
  }) => {
    await chapter.goto('periodic', 'tiles-you-can-hold');
    await expect(page.getByRole('note')).toHaveText(/^This chapter will turn printed and folded tiles/);
    await expect(page.getByRole('group', { name: /Interactive figure/ })).toHaveCount(0);
    await expect(page.getByRole('heading', { name: 'Proof boundary' })).toHaveCount(0);

    const status = page.getByRole('region', { name: 'Upcoming chapter' });
    await status.getByRole('link', { name: 'Back to Part 2: Building tilings' }).click();
    await expect(page).toHaveURL(/\/books\/periodic\/parts\/building-tilings$/);
  });

  test('index groups books by Series and filters non-exclusively by MSC2020 subject', async ({
    page,
    publication,
  }) => {
    await publication.gotoIndex();
    await expect(page.getByRole('heading', { name: 'Tilings & Discrete Geometry' })).toBeVisible();
    await expect(
      page.getByRole('heading', { name: 'Lattices & Higher-Dimensional Projections' }),
    ).toBeVisible();
    await expect(page.getByRole('heading', { name: 'Foundations & Verification' })).toBeVisible();

    const periodic = page.getByRole('link', { name: /Book I\s+Periodic Tilings & Symmetry/ });
    const aperiodic = page.getByRole('link', { name: /Book II\s+Aperiodic Order/ });
    const e8 = page.getByRole('link', { name: /Book I\s+E8 & Exceptional Symmetry/ });
    const filter = page.getByRole('region', { name: 'Filter by MSC2020 subject' });
    const open = () => filter.locator('summary').click();

    // 52C23 is shared across series: it keeps Aperiodic Order and E8, and drops Periodic Tilings.
    await open();
    await filter.getByRole('button', { name: /^52C23/ }).click();
    await expect(aperiodic).toBeVisible();
    await expect(e8).toBeVisible();
    await expect(periodic).toHaveCount(0);
    expect(new URL(page.url()).searchParams.get('msc')).toBe('52C23');

    // A whole area filters too: 17-XX appears only on E8.
    await open();
    await filter.getByRole('group', { name: 'Nonassociative rings and algebras' })
      .getByRole('button', { name: /^17-XX/ }).click();
    await expect(e8).toBeVisible();
    await expect(aperiodic).toHaveCount(0);
    expect(new URL(page.url()).searchParams.get('msc')).toBe('17-XX');

    await filter.getByRole('button', { name: /^Clear subject filter/ }).click();
    await expect(periodic).toBeVisible();
    await expect(aperiodic).toBeVisible();
    await expect(e8).toBeVisible();
    expect(new URL(page.url()).searchParams.has('msc')).toBe(false);
  });

  test('the subject filter follows the URL on logo, Back and shared links', async ({
    page,
    publication,
  }) => {
    const periodic = page.getByRole('link', { name: /Book I\s+Periodic Tilings & Symmetry/ });
    const e8 = page.getByRole('link', { name: /Book I\s+E8 & Exceptional Symmetry/ });

    await page.goto('/?msc=17B22');
    await expect(e8).toBeVisible();
    await expect(periodic).toHaveCount(0);

    await e8.click();
    await expect(page).toHaveURL(/\/books\/e8$/);
    await page.goBack();
    await expect(page).toHaveURL(/\/\?msc=17B22$/);
    await expect(e8).toBeVisible();
    await expect(periodic).toHaveCount(0);

    await page.getByRole('link', { name: 'Tessella', exact: true }).click();
    await expect(page).toHaveURL(/\/$/);
    await expect(periodic).toBeVisible();

    await page.goto('/?msc=37B15');
    await expect(periodic).toBeVisible();
    await expect(page.getByRole('button', { name: /Clear subject filter/ })).toHaveCount(0);
  });

  test('the book picker shows the active book on its own page', async ({ page, publication }) => {
    const picker = page.getByRole('navigation', { name: 'Books' }).first().locator('summary');
    await publication.gotoBook('aperiodic');
    await expect(picker).toContainText('Book II');
  });
});
