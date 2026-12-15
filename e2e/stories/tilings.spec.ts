import { test, expect } from './fixtures';

const patterns = [
  'Square Tiling',
  'Triangular Tiling',
  'Hexagonal Tiling',
  'Truncated Square',
  'Trihexagonal',
  'Elongated Triangular',
  'Snub Hexagonal',
  'Truncated Hexagonal',
  'Snub Square',
  'Rhombitrihexagonal',
  'Truncated Trihexagonal',
  'Penrose Tiling',
  'Ammann-Beenker',
];

test.describe('Tiling exploration', () => {
  test('every listed pattern renders a nonblank patch', async ({ explorer }) => {
    test.setTimeout(120_000);

    await test.step('Given the reader opens Explore', async () => {
      await explorer.goto();
      await expect.poll(() => explorer.canvasCoverage()).toBeGreaterThan(0.5);
      await expect.poll(() => explorer.canvasColorVariation()).toBeGreaterThan(0.02);
    });

    for (const pattern of patterns) {
      const previousFrame = await explorer.canvasDataUrl();
      await test.step(`When the reader selects ${pattern}`, async () => {
        await explorer.selectPattern(pattern);
      });

      await test.step(`Then ${pattern} renders a valid visible patch`, async () => {
        await expect.poll(() => explorer.canvasDataUrl()).not.toBe(previousFrame);
        await expect.poll(() => explorer.canvasCoverage()).toBeGreaterThan(0.5);
        await expect.poll(() => explorer.canvasColorVariation()).toBeGreaterThan(0.02);
      });
    }
  });

  test('Escape closes About and returns keyboard focus to its trigger', async ({ page, explorer }) => {
    await test.step('Given the reader opens About for the active tiling', async () => {
      await explorer.goto();
      const about = page.getByRole('button', { name: 'About this tiling' });
      await about.click();
      await expect(page.getByRole('dialog', { name: 'About Hexagonal Tiling' })).toBeVisible();
    });

    const about = page.getByRole('button', { name: 'About this tiling' });
    const dialog = page.getByRole('dialog', { name: 'About Hexagonal Tiling' });
    await test.step('When the reader presses Escape', async () => {
      await page.keyboard.press('Escape');
    });

    await test.step('Then the dialog closes and focus is restored', async () => {
      await expect(dialog).toBeHidden();
      await expect(about).toBeFocused();
    });
  });
});
