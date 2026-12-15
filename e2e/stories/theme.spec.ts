import { test, expect } from './fixtures';

test.describe('Theme preference', () => {
  test('theme changes persist after reload and synchronize between tabs', async ({
    page,
    context,
    explorer,
  }) => {
    let secondTab = page;

    await test.step('Given two tabs are open on the publication', async () => {
      await explorer.goto();
      secondTab = await context.newPage();
      await secondTab.goto('/book-1/explore');
      await expect(secondTab.getByRole('combobox', { name: 'Theme', exact: true })).toBeVisible();
    });

    const firstTheme = page.getByRole('combobox', { name: 'Theme', exact: true });
    const secondTheme = secondTab.getByRole('combobox', { name: 'Theme', exact: true });

    await test.step('When a reader chooses a theme in one tab', async () => {
      await firstTheme.selectOption('light');
      await expect(secondTheme).toHaveValue('light');
      await expect.poll(() => page.evaluate(() => localStorage.getItem('tessella-theme'))).toBe('light');
    });

    await test.step('Then the preference survives a reload and updates other tabs', async () => {
      await page.reload();
      await expect(firstTheme).toHaveValue('light');
      await secondTheme.selectOption('dark');
      await expect(firstTheme).toHaveValue('dark');
      await expect.poll(() => page.evaluate(() => localStorage.getItem('tessella-theme'))).toBe('dark');
      const url = new URL(page.url());
      expect(url.searchParams.has('theme')).toBe(false);
      expect(url.searchParams.has('renderer')).toBe(false);
    });
  });
});
