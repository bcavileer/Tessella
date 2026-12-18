import { expect, test } from '@playwright/test';
import type { Locator, Page } from '@playwright/test';

const chapterPath = '/books/numbers-on-the-line/chapters/rational-numbers';
const stageName = 'Number line from 0 to 2 with a row of equal steps laid from 0 and a movable flag';
const UNIT = 2.4;

// Screen position of a point given in the instrument's drawing units.
async function stagePoint(stage: Locator, x: number, y: number) {
  return stage.evaluate((element, point) => {
    const svg = element as SVGSVGElement;
    const transform = svg.getScreenCTM();
    if (!transform) throw new Error('The stage SVG has no screen transform.');
    const screen = new DOMPoint(point.x, point.y).matrixTransform(transform);
    return { x: screen.x, y: screen.y };
  }, { x, y });
}

async function drag(page: Page, from: { x: number; y: number }, to: { x: number; y: number }) {
  await page.mouse.move(from.x, from.y);
  await page.mouse.down();
  await page.mouse.move(to.x, to.y, { steps: 8 });
  await page.mouse.up();
}

test('dragging and keyboard input reach a miss and an exact landing', async ({ page }) => {
  await page.goto(chapterPath);

  await expect(page.getByRole('heading', { name: 'Rational numbers' })).toBeVisible();
  const stage = page.getByRole('group', { name: stageName });
  const status = page.getByRole('status');
  await stage.scrollIntoViewIfNeeded();
  await expect(status).toContainText('Step misses 1');

  // The handle starts on the third mark at 0.9; pulling it onto 1 gives thirds.
  await drag(page, await stagePoint(stage, 0.9 * UNIT, 0.68), await stagePoint(stage, UNIT, 0.68));
  await expect(status).toContainText('3 steps land on 1, but 2 steps fall short of the flag and 3 overshoot.');

  // Squeezing the third mark back to three quarters puts the fourth mark on 1.
  await drag(page, await stagePoint(stage, UNIT, 0.68), await stagePoint(stage, 0.75 * UNIT, 0.68));
  await expect(status).toContainText('4 steps land on 1 and 3 land on the flag, so the flag is 3/4.');

  // Dragging the flag onto the next mark names it by the same step.
  await drag(page, await stagePoint(stage, 0.75 * UNIT, -1), await stagePoint(stage, 1.26 * UNIT, -1));
  await expect(status).toContainText('so the flag is 5/4.');

  const stretch = page.getByRole('button', { name: /Stretch the row of steps/ });
  await stretch.focus();
  await stretch.press('Shift+ArrowRight');
  await expect(status).toContainText('Step misses 1');
  await stretch.press('Enter');
  await expect(status).toContainText('Lands on both');
  await stretch.press('Escape');
  await expect(status).toContainText('3 steps fall short of 1 and 4 overshoot');
});

test('keeps the stage and its labels usable at a narrow viewport', async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto(chapterPath);

  const stage = page.getByRole('group', { name: stageName });
  await expect(stage).toBeVisible();
  await expect(page.getByRole('button', { name: 'Reset' })).toBeVisible();
  const bounds = await stage.boundingBox();
  expect(bounds?.width).toBeLessThanOrEqual(390);
  const label = await stage.getByText('Stretch', { exact: true }).boundingBox();
  expect(label?.height).toBeGreaterThanOrEqual(10);
  const hasHorizontalOverflow = await page.evaluate(
    () => document.documentElement.scrollWidth > document.documentElement.clientWidth,
  );
  expect(hasHorizontalOverflow).toBe(false);
});
