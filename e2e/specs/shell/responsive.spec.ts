import { expect, test } from '../../fixtures';

test.describe('Narrow mobile layout', { tag: ['@shell'] }, () => {
  test.use({ viewport: { width: 320, height: 700 } });

  test('Book I index and chapters fit 320px width without horizontal overflow', async ({
    page,
    publication,
  }) => {
    await publication.gotoBook1();
    await expect(page.getByRole('heading', { name: 'Contents' })).toBeVisible();
    const subtitle = page.getByText(
      'How do simple local rules produce patterns that cover the plane?',
    );
    await expect(subtitle).toBeVisible();
    expect(await subtitle.evaluate((el) => el.scrollWidth <= el.clientWidth)).toBe(true);

    for (const path of ['/book-1', '/book-1/chapter/2.4']) {
      await page.goto(path);
      await expect(publication.lenses).toBeVisible();
      expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(
        320,
      );
    }
  });

  test('Chapter 1.1 interactive instrument fits 320px width in dark and light themes', async ({
    page,
    publication,
    chapter,
  }) => {
    await chapter.goto('1.1');
    const grid = chapter.figure.getByRole('img', { name: /Fixed solid square grid/ });

    for (const preference of ['dark', 'light'] as const) {
      await publication.themeSelect.selectOption(preference);
      await expect(grid).toBeVisible();
      await expect
        .poll(() => page.evaluate(() => document.documentElement.scrollWidth))
        .toBeLessThanOrEqual(320);
    }
  });
});
