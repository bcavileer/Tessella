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
        'Raise the detail level to redraw smaller tiles, then compare the rhombi with the kites and darts.',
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
      const proofBoundaryScope = page
        .getByRole('region', { name: 'Proof boundary' })
        .getByRole('link', { name: 'Proof Scope', exact: true });
      const proofBoundaryUrl = new URL(await proofBoundaryScope.getAttribute('href') ?? '', page.url());
      expect(proofBoundaryUrl.pathname).toBe('/book-1/proof');
      expect(proofBoundaryUrl.searchParams.get('figure')).toBe('3.2');
      expect(proofBoundaryUrl.searchParams.get('penroseType')).toBe('P2');

      await page.getByRole('button', { name: 'Reset to figure' }).click();
      await expect(page.getByRole('combobox', { name: 'Penrose Type' })).toContainText('P3');
      await explore.click();
      await expect(page).toHaveURL(/\/book-1\/explore/);
      expect(new URL(page.url()).searchParams.get('figure')).toBe('3.2');
      await expect.poll(() => explorer.canvasCoverage()).toBeGreaterThan(0.5);
    });
  });

  test('a reader turns and recolours a figure, checks its Lean source, and returns', async ({
    page,
  }) => {
    await test.step('Given the reader opens a chapter with inline view controls', async () => {
      await page.goto('/book-1/chapter/1.7');
      await expect(page.getByRole('heading', { name: '1.7 Symmetry in colour' })).toBeVisible();
      await expect(page.getByText('Angle: 0°')).toBeVisible();
    });

    await test.step('When they turn the figure and change its colour scheme', async () => {
      const figure = page.getByRole('group', { name: /Interactive figure 1\.7/ });
      await figure.getByRole('slider').focus();
      await page.keyboard.press('ArrowRight');
      await expect(page.getByText('Angle: 3°')).toBeVisible();
      const scheme = page.getByRole('combobox', { name: 'Colour scheme' });
      await scheme.click();
      await page.getByRole('option', { name: 'Ocean Blues' }).click();
      await expect(scheme).toContainText('Ocean Blues');
    });

    await test.step('Then the lens link carries the adjusted view', async () => {
      const href = await page.getByRole('link', { name: 'Open in Explore' }).getAttribute('href');
      const url = new URL(href ?? '', page.url());
      expect(url.searchParams.get('figure')).toBe('1.7');
      expect(url.searchParams.get('rotation')).toBe('3');
      expect(url.searchParams.get('colorScheme')).toBe('ocean');
    });

    await test.step('When they open a cited Lean theorem and go back', async () => {
      await page.getByRole('list', { name: 'Lean sources' }).getByRole('link').first().click();
      await expect(page).toHaveURL(/\/source\//);
      const source = page.getByRole('list', { name: /Lean source for/ });
      const declaration = source.getByRole('listitem')
        .filter({ hasText: 'triangular_point_group_action' }).first();
      await expect(declaration).toHaveClass(/is-highlighted/);
      await page.getByRole('link', { name: 'Back to chapter' }).click();
    });

    await test.step('Then they are back on the chapter with the adjusted view intact', async () => {
      await expect(page).toHaveURL(/\/book-1\/chapter\/1\.7\?.*#proof-boundary$/);
      await expect(page.getByRole('heading', { name: 'Proof boundary' })).toBeInViewport();
      await expect(page.getByRole('heading', { name: '1.7 Symmetry in colour' })).toBeVisible();
      await expect(page.getByText('Angle: 3°')).toBeVisible();
      await expect(page.getByRole('combobox', { name: 'Colour scheme' })).toContainText('Ocean Blues');
    });
  });

  test('returning from a citation restores the chapter reading position', async ({ page }) => {
    await page.goto('/book-1/chapter/1.2');
    const citation = page.getByRole('link', { name: 'Hexagonal point group D6' });
    await citation.scrollIntoViewIfNeeded();
    await expect(citation).toBeInViewport();
    const before = await page.evaluate(() => window.scrollY);
    expect(before).toBeGreaterThan(0);

    await citation.click();
    const theorem = page.locator('.lean-source-line.is-highlighted').first();
    await expect(theorem).toBeInViewport();
    const sourcePosition = await page.evaluate(() => window.scrollY);
    await page.getByRole('link', { name: 'Back to chapter' }).click();

    await expect(page).toHaveURL(/\/book-1\/chapter\/1\.2$/);
    await expect(citation).toBeInViewport();
    await expect.poll(() => page.evaluate(() => window.scrollY)).toBeCloseTo(before, 0);

    await page.goForward();
    await expect(theorem).toBeInViewport();
    await expect.poll(() => page.evaluate(() => window.scrollY)).toBeCloseTo(sourcePosition, 0);
  });

  test('reloading a chapter keeps the reader at the same place', async ({ page }) => {
    await page.goto('/book-1/chapter/1.2');
    const citation = page.getByRole('link', { name: 'Hexagonal point group D6' });
    await citation.scrollIntoViewIfNeeded();
    const before = await page.evaluate(() => window.scrollY);
    expect(before).toBeGreaterThan(0);

    await page.reload();
    await expect(page.getByRole('heading', { name: 'Proof boundary' })).toBeVisible();
    await expect.poll(() => page.evaluate(() => window.scrollY)).toBeCloseTo(before, 0);
    await expect(citation).toBeInViewport();

    await citation.click();
    await expect(page.locator('.lean-source-line.is-highlighted').first()).toBeInViewport();
    await page.getByRole('link', { name: 'Back to chapter' }).click();
    await expect(citation).toBeInViewport();
  });

  test('default-hexagonal chapter state survives Lean-source return and reset', async ({ page }) => {
    await page.goto('/book-1/chapter/1.2');
    await expect(page.getByText('Angle: 30°')).toBeVisible();
    const rotation = page.getByRole('slider', { name: 'Rotation' });
    await rotation.focus();
    await page.keyboard.press('ArrowRight');
    await expect(page.getByText('Angle: 33°')).toBeVisible();

    const proofBoundary = page.getByRole('region', { name: 'Proof boundary' });
    await proofBoundary.getByRole('link', { name: 'Hexagonal point group D6' }).click();
    const declaration = page.getByRole('list', { name: /Lean source for/ })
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

    await page.getByRole('button', { name: 'Reset to figure' }).click();
    await expect(page.getByText('Angle: 30°')).toBeVisible();
  });

  test('Lean-source return preserves a hash colour and later query settings', async ({ page }) => {
    const renderStyle = encodeURIComponent(JSON.stringify({
      gridColor: '#123456',
      groutColor: '#abcdef',
    }));
    const returnTo = `/book-1/chapter/1.7?tiling=triangular&figure=1.7&renderStyle=${renderStyle}&rotation=33`;
    const sourceSearch = new URLSearchParams({
      theorem: 'triangular_point_group_action',
      returnTo,
    });

    await page.goto(`/source/TessellaProofs.Periodic.PointGroup?${sourceSearch}`);
    await expect(page.getByRole('list', { name: /Lean source for/ })).toBeVisible();
    await expect(page.getByRole('link', { name: 'Back to chapter' }))
      .toHaveAttribute('href', returnTo);
  });

  test('prose-only chapters label their unscoped Proof Scope destination', async ({ page }) => {
    await page.goto('/book-1/chapter/5.5');
    const proofBoundary = page.getByRole('region', { name: 'Proof boundary' });
    const link = proofBoundary.getByRole('link', { name: 'General Proof Scope', exact: true });
    await expect(link).toHaveAttribute('href', '/book-1/proof');
  });

  test('an unwritten chapter shows a calm upcoming notice instead of a figure', async ({ page }) => {
    await page.goto('/book-1/chapter/4.1');
    await expect(page.getByRole('note')).toHaveText(/^What changes when Conway’s Game of Life/);
    await expect(page.getByRole('group', { name: /Interactive figure/ })).toHaveCount(0);
    await expect(page.getByRole('heading', { name: 'Proof boundary' })).toHaveCount(0);
    const status = page.getByRole('region', { name: 'Upcoming chapter' });
    await status.getByRole('link', { name: 'Continue reading: 5.1 What a proof checker does' }).click();
    await expect(page).toHaveURL(/\/book-1\/chapter\/5\.1$/);
  });

  test('a chapter states its idea before placing the figure inside the argument', async ({ page }) => {
    await page.goto('/book-1/chapter/1.1');
    await expect(page.locator('article > figure')).toBeVisible();
    const order = await page.locator('article > *').evaluateAll((nodes) =>
      nodes.map((node) => node.tagName.toLowerCase()),
    );
    expect(order.slice(0, 3)).toEqual(['p', 'p', 'figure']);
    await page.getByText('How to read this').click();
    await expect(page.getByText('A proof that the visible frame is covered exactly once, with no gaps or overlaps.')).toBeVisible();
  });

  test('a Part page introduces its own topic', async ({ page }) => {
    await page.goto('/book-1/part/3');
    await expect(page.getByText(/^Some tilings are perfectly ordered yet never repeat/)).toBeVisible();
  });

  test('the publication fits a narrow phone without sideways scrolling', async ({ page }) => {
    await page.setViewportSize({ width: 320, height: 700 });
    await page.goto('/book-1');
    await expect(page.getByRole('heading', { name: 'Contents' })).toBeVisible();
    const subtitle = page.getByText('How do simple local rules produce patterns that cover the plane?');
    await expect(subtitle).toBeVisible();
    expect(await subtitle.evaluate((el) => el.scrollWidth <= el.clientWidth)).toBe(true);
    for (const path of ['/book-1', '/book-1/chapter/2.4']) {
      await page.goto(path);
      await expect(page.getByRole('navigation', { name: 'Lenses' })).toBeVisible();
      expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(320);
    }
  });
});
