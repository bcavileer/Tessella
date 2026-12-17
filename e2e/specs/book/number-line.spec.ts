import { expect, test } from '@playwright/test';

const chapterPath = '/books/numbers-on-the-line/chapters/fractions-and-irrational-positions';
const axisName = 'Interactive number line with rational ticks and named irrational positions';

test('dragging and keyboard input reach exact rational and irrational positions', async ({ page }) => {
  const wheelWarnings: string[] = [];
  page.on('console', message => {
    if (message.text().includes('Unable to preventDefault inside passive event listener')) {
      wheelWarnings.push(message.text());
    }
  });
  await page.goto(chapterPath);

  await expect(page.getByRole('heading', { name: 'Fractions and irrational positions' })).toBeVisible();
  const axis = page.getByRole('group', { name: axisName });
  const slider = page.getByRole('slider', { name: 'Current number-line position' });
  const status = page.getByRole('status');
  await expect(slider).toHaveAttribute('aria-valuetext', '1, rational');
  await axis.scrollIntoViewIfNeeded();

  const points = await axis.evaluate((element) => {
    const svg = element as SVGSVGElement;
    const transform = svg.getScreenCTM();
    if (!transform) throw new Error('The number-line SVG has no screen transform.');
    const toScreen = (x: number, y: number) => {
      const point = svg.createSVGPoint();
      point.x = x;
      point.y = y;
      const screen = point.matrixTransform(transform);
      return { x: screen.x, y: screen.y };
    };
    return {
      start: toScreen(280, 102),
      sqrt2: toScreen(400 + (Math.SQRT2 - 1.5) * 240, 102),
    };
  });
  await page.mouse.move(points.start.x, points.start.y);
  await page.mouse.down();
  await page.mouse.move(points.sqrt2.x, points.sqrt2.y, { steps: 8 });
  await page.mouse.up();
  await expect(status).toContainText('Irrational target');
  await expect(status).toContainText('√2');

  await page.getByRole('button', { name: 'Reset' }).click();
  await slider.focus();
  await slider.press('ArrowRight');
  await expect(status).toContainText('4/3 is selected exactly.');
  await slider.press('Shift+ArrowRight');
  await expect(status).toContainText('The marker names √2');
  await slider.press('Escape');
  await expect(status).toContainText('1 is selected exactly.');

  await page.mouse.move(points.start.x, points.start.y);
  await page.mouse.wheel(0, -400);
  await expect(page.getByText('Fractions through denominator 4')).toBeVisible();
  expect(wheelWarnings).toEqual([]);
});

test('keeps the axis and controls usable at a narrow viewport', async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto(chapterPath);

  const axis = page.getByRole('group', { name: axisName });
  await expect(axis).toBeVisible();
  await expect(page.getByRole('button', { name: 'Zoom in' })).toBeVisible();
  await expect(page.getByRole('button', { name: 'Zoom out' })).toBeVisible();
  const bounds = await axis.boundingBox();
  expect(bounds?.width).toBeLessThanOrEqual(390);
  expect(bounds?.height).toBeLessThanOrEqual(100);
  const rationalLabel = await axis.getByText('1/3', { exact: true }).boundingBox();
  const sqrtTwoLabel = await axis.getByText('√2', { exact: true }).boundingBox();
  const phiLabel = await axis.getByText('φ', { exact: true }).boundingBox();
  expect(rationalLabel?.height).toBeGreaterThanOrEqual(10);
  expect(sqrtTwoLabel?.height).toBeGreaterThanOrEqual(10);
  expect(phiLabel?.height).toBeGreaterThanOrEqual(10);
  if (!sqrtTwoLabel || !phiLabel) throw new Error('The irrational target labels have no layout bounds.');
  expect(sqrtTwoLabel.x + sqrtTwoLabel.width).toBeLessThanOrEqual(phiLabel.x);
  const hasHorizontalOverflow = await page.evaluate(
    () => document.documentElement.scrollWidth > document.documentElement.clientWidth,
  );
  expect(hasHorizontalOverflow).toBe(false);
});
