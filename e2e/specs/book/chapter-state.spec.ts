import { expect, test } from '../../fixtures';

test.describe('Chapter state, reset, and citation return', { tag: ['@book'] }, () => {
  test('adjusting a pinned chapter figure updates lens links and resets cleanly', async ({
    page,
    publication,
    chapter,
    explorer,
  }) => {
    await publication.gotoBook1();
    await page.getByRole('link', { name: 'Order without repetition', exact: true }).click();
    await expect(page).toHaveURL(/\/book-1\/part\/3$/);
    await page.getByRole('link', { name: /3\.2 Growing by subdivision/ }).click();
    await expect(page).toHaveURL(/\/book-1\/chapter\/3\.2/);
    await expect(page.getByRole('heading', { name: '3.2 Growing by subdivision' })).toBeVisible();

    await expect(
      page.getByText(
        'Raise the detail level to redraw smaller tiles, then compare the rhombi with the kites and darts.',
      ),
    ).toBeVisible();
    const penroseType = page.getByRole('combobox', { name: 'Penrose Type' });
    await penroseType.click();
    await page.getByRole('option', { name: /^P2/ }).click();
    await expect(penroseType).toContainText('P2');
    await expect.poll(() => explorer.canvasCoverage()).toBeGreaterThan(0.5);

    for (const link of [chapter.openInExploreLink, chapter.inspectProofScopeLink]) {
      const url = new URL((await link.getAttribute('href')) ?? '', page.url());
      expect(url.searchParams.get('figure')).toBe('3.2');
      expect(url.searchParams.get('penroseType')).toBe('P2');
    }

    const proofBoundaryScope = chapter.proofBoundary.getByRole('link', {
      name: 'Proof Scope',
      exact: true,
    });
    const proofBoundaryUrl = new URL(
      (await proofBoundaryScope.getAttribute('href')) ?? '',
      page.url(),
    );
    expect(proofBoundaryUrl.pathname).toBe('/book-1/proof');
    expect(proofBoundaryUrl.searchParams.get('figure')).toBe('3.2');
    expect(proofBoundaryUrl.searchParams.get('penroseType')).toBe('P2');

    await chapter.resetButton.click();
    await expect(penroseType).toContainText('P3');

    await chapter.openInExploreLink.click();
    await expect(page).toHaveURL(/\/book-1\/explore/);
    expect(new URL(page.url()).searchParams.get('figure')).toBe('3.2');
    await expect.poll(() => explorer.canvasCoverage()).toBeGreaterThan(0.5);
  });

  test('inline view changes survive visiting a cited Lean theorem and returning', async ({
    page,
    chapter,
  }) => {
    await chapter.goto('1.7');
    await expect(page.getByRole('heading', { name: '1.7 Symmetry in colour' })).toBeVisible();
    await expect(page.getByText('Angle: 0°')).toBeVisible();

    const figureGroup = page.getByRole('group', { name: /Interactive figure 1\.7/ });
    await figureGroup.getByRole('slider').focus();
    await page.keyboard.press('ArrowRight');
    await expect(page.getByText('Angle: 3°')).toBeVisible();

    const scheme = page.getByRole('combobox', { name: 'Colour scheme' });
    await scheme.click();
    await page.getByRole('option', { name: 'Ocean Blues' }).click();
    await expect(scheme).toContainText('Ocean Blues');

    const exploreUrl = new URL(
      (await chapter.openInExploreLink.getAttribute('href')) ?? '',
      page.url(),
    );
    expect(exploreUrl.searchParams.get('figure')).toBe('1.7');
    expect(exploreUrl.searchParams.get('rotation')).toBe('3');
    expect(exploreUrl.searchParams.get('colorScheme')).toBe('ocean');

    await chapter.openFirstLeanSource();
    await expect(page).toHaveURL(/\/source\//);
    const declaration = page
      .getByRole('list', { name: /Lean source for/ })
      .getByRole('listitem')
      .filter({ hasText: 'triangular_point_group_action' })
      .first();
    await expect(declaration).toHaveClass(/is-highlighted/);

    await page.getByRole('link', { name: 'Back to chapter' }).click();
    await expect(page).toHaveURL(/\/book-1\/chapter\/1\.7\?.*#proof-boundary$/);
    await expect(page.getByRole('heading', { name: 'Proof boundary' })).toBeInViewport();
    await expect(page.getByText('Angle: 3°')).toBeVisible();
    await expect(scheme).toContainText('Ocean Blues');
  });

  test('default-hexagonal chapter state survives Lean-source return and reset', async ({
    page,
    chapter,
  }) => {
    await chapter.goto('1.2');
    await expect(page.getByText('Angle: 30°')).toBeVisible();

    const rotation = page.getByRole('slider', { name: 'Rotation' });
    await rotation.focus();
    await page.keyboard.press('ArrowRight');
    await expect(page.getByText('Angle: 33°')).toBeVisible();

    await chapter.proofBoundary.getByRole('link', { name: 'Hexagonal point group D6' }).click();
    const declaration = page
      .getByRole('list', { name: /Lean source for/ })
      .getByRole('listitem')
      .filter({ hasText: 'hexagonal_point_group_action' })
      .first();
    await expect(declaration).toHaveClass(/is-highlighted/);

    const returnLink = page.getByRole('link', { name: 'Back to chapter' });
    await expect(returnLink).toHaveAttribute('href', /tiling=hexagonal/);
    await expect(returnLink).toHaveAttribute('href', /rotation=33/);
    await returnLink.click();

    await expect(page).toHaveURL(/\/book-1\/chapter\/1\.2\?/);
    await expect(page.getByText('Angle: 33°')).toBeVisible();

    await chapter.resetButton.click();
    await expect(page.getByText('Angle: 30°')).toBeVisible();
  });

  test('returning from a citation and going forward restore scroll positions', async ({
    page,
    chapter,
  }) => {
    await chapter.goto('1.2');
    const citation = page.getByRole('link', { name: 'Hexagonal point group D6' });
    await citation.scrollIntoViewIfNeeded();
    await expect(citation).toBeInViewport();
    const before = await chapter.scrollY();
    expect(before).toBeGreaterThan(0);

    await citation.click();
    const theorem = page.locator('.lean-source-line.is-highlighted').first();
    await expect(theorem).toBeInViewport();
    const sourcePosition = await chapter.scrollY();

    await page.getByRole('link', { name: 'Back to chapter' }).click();
    await expect(page).toHaveURL(/\/book-1\/chapter\/1\.2$/);
    await expect(citation).toBeInViewport();
    await expect.poll(() => chapter.scrollY()).toBeCloseTo(before, 0);

    await page.goForward();
    await expect(theorem).toBeInViewport();
    await expect.poll(() => chapter.scrollY()).toBeCloseTo(sourcePosition, 0);
  });

  test('reloading a chapter keeps the reader at the same reading position', async ({
    page,
    chapter,
  }) => {
    await chapter.goto('1.2');
    const citation = page.getByRole('link', { name: 'Hexagonal point group D6' });
    await citation.scrollIntoViewIfNeeded();
    const before = await chapter.scrollY();
    expect(before).toBeGreaterThan(0);

    await page.reload();
    await expect(page.getByRole('heading', { name: 'Proof boundary' })).toBeVisible();
    await expect.poll(() => chapter.scrollY()).toBeCloseTo(before, 0);
    await expect(citation).toBeInViewport();

    await citation.click();
    await expect(page.locator('.lean-source-line.is-highlighted').first()).toBeInViewport();
    await page.getByRole('link', { name: 'Back to chapter' }).click();
    await expect(citation).toBeInViewport();
  });
});
