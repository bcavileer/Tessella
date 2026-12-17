import { expect, test } from '@playwright/test';

const instrumentPath = '/instruments/600-cell-sections?book=e8';
const canvasName = 'Interactive three-dimensional hyperplane section of the 600-cell';

test.describe('600-cell section instrument @gpu', () => {
  test('slices, snaps to exact directions, orbits, and resets on WebGPU', async ({ page }) => {
    const pageErrors: string[] = [];
    const wheelWarnings: string[] = [];
    page.on('pageerror', error => pageErrors.push(error.message));
    page.on('console', message => {
      if (message.text().includes('Unable to preventDefault inside passive event listener')) {
        wheelWarnings.push(message.text());
      }
    });
    await page.goto(instrumentPath);

    const canvas = page.getByRole('img', { name: canvasName });
    const status = page.getByRole('status');
    await expect(canvas).toBeVisible();
    await expect(page.getByText('WebGPU', { exact: true })).toBeVisible();
    await expect(status).toContainText('Continuous section');
    await expect(page.getByRole('alert')).toHaveCount(0);
    await page.getByRole('button', { name: 'Vertex', exact: true }).click();
    await expect(status).toContainText(/Vertex direction · V \d+ · E \d+ · F \d+ · V − E \+ F = 2/);

    const bounds = await canvas.boundingBox();
    if (!bounds) throw new Error('The 600-cell section canvas has no layout bounds.');
    await page.mouse.move(bounds.x + bounds.width / 2, bounds.y + bounds.height / 2);
    await page.mouse.wheel(0, 120);
    expect(wheelWarnings).toEqual([]);
    await page.mouse.move(bounds.x + bounds.width / 2, bounds.y + bounds.height / 2);
    await page.mouse.down();
    await page.mouse.move(bounds.x + bounds.width / 2 + 120, bounds.y + bounds.height / 2 + 80, { steps: 8 });
    await page.mouse.up();
    await expect(status).toContainText('Continuous section');

    await page.getByRole('button', { name: 'Face', exact: true }).click();
    await expect(status).toContainText(/Face direction · V \d+ · E \d+ · F \d+ · V − E \+ F = 2/);
    await canvas.focus();
    await page.keyboard.press('Escape');
    await expect(status).toContainText('Continuous section');
    await expect(page.getByRole('alert')).toHaveCount(0);
    expect(pageErrors).toEqual([]);
  });

  test('uses the WebGL2 fallback and remains usable at a narrow viewport', async ({ page }) => {
    await page.addInitScript(() => {
      Object.defineProperty(navigator, 'gpu', { configurable: true, value: undefined });
    });
    await page.setViewportSize({ width: 390, height: 844 });
    await page.goto(instrumentPath);

    const canvas = page.getByRole('img', { name: canvasName });
    const status = page.getByRole('status');
    await expect(canvas).toBeVisible();
    await expect(page.getByText(/^WebGL2 fallback:/)).toBeVisible();
    await page.getByRole('button', { name: 'Cell', exact: true }).click();
    await expect(status).toContainText(/Cell direction · V \d+ · E \d+ · F \d+ · V − E \+ F = 2/);
    await expect(page.getByRole('button', { name: 'Reset' })).toBeVisible();
    const pixels = await page.evaluate(() => {
      const canvas = document.querySelector('canvas');
      const gl = canvas?.getContext('webgl2');
      if (!canvas || !gl) throw new Error('The WebGL2 fallback canvas is unavailable.');
      gl.finish();
      const values = new Uint8Array(canvas.width * canvas.height * 4);
      gl.readPixels(0, 0, canvas.width, canvas.height, gl.RGBA, gl.UNSIGNED_BYTE, values);
      let nonBackground = 0;
      let darkInk = 0;
      for (let index = 0; index < values.length; index += 4) {
        if (values[index] !== 237 || values[index + 1] !== 235 || values[index + 2] !== 224) {
          nonBackground++;
        }
        if (values[index] < 70 && values[index + 1] < 80 && values[index + 2] < 90) darkInk++;
      }
      return { error: gl.getError(), nonBackground, darkInk };
    });
    expect(pixels.error).toBe(0);
    expect(pixels.nonBackground).toBeGreaterThan(50);
    expect(pixels.darkInk).toBeGreaterThan(0);
    expect(await page.evaluate(
      () => document.documentElement.scrollWidth <= document.documentElement.clientWidth,
    )).toBe(true);

    const initialWidth = await canvas.evaluate(element => (element as HTMLCanvasElement).width);
    await page.setViewportSize({ width: 768, height: 600 });
    await expect.poll(() => canvas.evaluate(element => (element as HTMLCanvasElement).width))
      .toBeGreaterThan(initialWidth);
  });
});
