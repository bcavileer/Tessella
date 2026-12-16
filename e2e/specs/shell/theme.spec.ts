import { expect, test } from '../../fixtures';

test.describe('Theme preference', { tag: ['@shell'] }, () => {
  test('persists across reload and synchronizes across tabs without polluting the URL', async ({
    page,
    context,
    publication,
    workbench,
  }) => {
    await workbench.goto();
    const secondTab = await context.newPage();
    await secondTab.goto('/instruments/tiling-workbench?book=periodic');
    const secondTheme = secondTab.getByRole('combobox', { name: 'Theme', exact: true });
    await expect(secondTheme).toBeVisible();

    await publication.themeSelect.selectOption('light');
    await expect(secondTheme).toHaveValue('light');
    await expect.poll(() => page.evaluate(() => localStorage.getItem('tessella-theme'))).toBe('light');

    await page.reload();
    await expect(publication.themeSelect).toHaveValue('light');

    await secondTheme.selectOption('dark');
    await expect(publication.themeSelect).toHaveValue('dark');
    await expect.poll(() => page.evaluate(() => localStorage.getItem('tessella-theme'))).toBe('dark');

    const url = new URL(page.url());
    expect(url.searchParams.has('theme')).toBe(false);
    expect(url.searchParams.has('renderer')).toBe(false);
  });
});
