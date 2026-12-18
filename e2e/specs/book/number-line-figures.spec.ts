import { expect, test } from '@playwright/test';
import type { Locator, Page } from '@playwright/test';

const book = '/books/numbers-on-the-line/chapters';

async function stagePoint(stage: Locator, x: number, y: number) {
  return stage.evaluate((element, point) => {
    const transform = (element as SVGSVGElement).getScreenCTM();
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

async function expectInsideViewport(page: Page, locator: Locator) {
  const box = await locator.boundingBox();
  const width = page.viewportSize()?.width ?? 0;
  expect(box).not.toBeNull();
  expect(box!.x).toBeGreaterThanOrEqual(0);
  expect(box!.x + box!.width).toBeLessThanOrEqual(width + 1);
}

test('the midpoint endpoints follow a drag and the keyboard', async ({ page }) => {
  await page.goto(`${book}/no-next-fraction`);
  const stage = page.getByRole('group', { name: /two movable endpoints and their midpoint/ });
  const status = page.getByRole('status');
  await stage.scrollIntoViewIfNeeded();
  await expect(status).toContainText('Midpoint 5/12');

  // Endpoint b starts at 1/2 (drawing x 2.4); dragging it to 1 gives the midpoint of 1/3 and 1.
  await drag(page, await stagePoint(stage, 2.4, -0.7), await stagePoint(stage, 4.8, -0.7));
  await expect(status).toContainText('Midpoint 2/3');

  const a = page.getByRole('button', { name: 'Move endpoint a' });
  await a.focus();
  await a.press('ArrowLeft');
  await expect(status).toContainText('Midpoint 9/14');
  await a.press('Escape');
  await expect(status).toContainText('Midpoint 5/12');
});

test('the triangles settle into the corners around the square on the diagonal', async ({ page }) => {
  await page.goto(`${book}/the-diagonal-of-a-square`);
  const status = page.getByRole('status');
  const slider = page.getByRole('slider', { name: 'Rearrange' });
  await slider.scrollIntoViewIfNeeded();
  await expect(status).toContainText('Uncovered area 2');
  await slider.focus();
  await slider.press('End');
  await expect(status).toContainText('Square on the diagonal: area 2');
  await slider.press('Escape');
  await expect(status).toContainText('Uncovered area 2');
});

test('the near-miss figure steps through the approximations', async ({ page }) => {
  await page.goto(`${book}/missing-by-one`);
  const status = page.getByRole('status');
  const slider = page.getByRole('slider', { name: 'Approximation' });
  await slider.scrollIntoViewIfNeeded();
  await expect(status).toContainText('Short by one small square');
  await slider.focus();
  await slider.press('ArrowRight');
  await expect(status).toContainText('Over by one small square');
  await slider.press('End');
  await expect(status).toContainText('2 × 408² = 332928');
});

test('the parity figure follows the argument for the chosen pair', async ({ page }) => {
  await page.goto(`${book}/no-step-fits-the-diagonal`);
  const status = page.getByRole('status');
  const p = page.getByRole('slider', { name: 'p', exact: true });
  await p.scrollIntoViewIfNeeded();
  await expect(status).toContainText('49 is odd and 50 is even.');
  await p.focus();
  await p.press('ArrowRight');
  await expect(status).toContainText('but q = 5 is odd');
});

test('the new figures fit a narrow viewport', async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  for (const chapter of ['no-next-fraction', 'the-diagonal-of-a-square', 'missing-by-one', 'no-step-fits-the-diagonal']) {
    await page.goto(`${book}/${chapter}`);
    const figure = page.locator('figure').filter({ has: page.getByRole('status') });
    await figure.scrollIntoViewIfNeeded();
    await expectInsideViewport(page, figure.locator('svg').first());
    await expectInsideViewport(page, figure.getByRole('status'));
  }
});
