#!/usr/bin/env node
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { chromium } from 'playwright';

const port = process.env.PORT || '43739';
const baseUrl = process.env.E2E_BASE_URL || `http://127.0.0.1:${port}/`;
const server = process.env.E2E_BASE_URL ? null : spawn(
  process.execPath, ['node_modules/vite/bin/vite.js', '--host', '127.0.0.1', '--port', port, '--strictPort'],
  { stdio: ['ignore', 'pipe', 'pipe'] },
);
let serverOutput = '';
server?.stdout.on('data', chunk => { serverOutput += chunk; });
server?.stderr.on('data', chunk => { serverOutput += chunk; });
let browser;

try {
  for (let attempt = 0; attempt < 100; attempt++) {
    if (server && server.exitCode !== null) throw new Error(`Server failed: ${serverOutput}`);
    try {
      if ((await fetch(baseUrl)).ok) break;
    } catch {
      // Wait for the test server.
    }
    if (attempt === 99) throw new Error(`Server not ready: ${serverOutput}`);
    await new Promise(resolve => setTimeout(resolve, 100));
  }

  browser = await chromium.launch(process.env.CHROMIUM_PATH
    ? { executablePath: process.env.CHROMIUM_PATH }
    : {});
  const context = await browser.newContext({
    viewport: { width: 1400, height: 900 },
    colorScheme: 'dark',
    reducedMotion: 'reduce',
  });
  const page = await context.newPage();
  await page.addInitScript(() => localStorage.setItem('tessella.renderer.v1', 'canvas'));
  await page.goto(baseUrl, { waitUntil: 'networkidle' });
  await page.locator('canvas[data-active-renderer="true"]').waitFor();
  await page.evaluate(() => document.fonts.ready);
  const appearance = page.getByRole('combobox', { name: 'Appearance', exact: true });
  const isDark = () => page.evaluate(() => document.documentElement.classList.contains('dark'));
  assert.equal(await appearance.inputValue(), 'system');
  assert.equal(await isDark(), true, 'system preference starts in dark mode');

  const canvas = page.locator('canvas[data-active-renderer="true"]');
  const original = await canvas.evaluate(element => element.toDataURL());
  const originalUrl = page.url();
  await appearance.selectOption('light');
  assert.equal(await isDark(), false);
  assert.equal(await page.evaluate(() => localStorage.getItem('tessella-theme')), 'light');
  assert.equal(await canvas.evaluate(element => element.toDataURL()), original, 'theme does not change canvas pixels');
  assert.equal(page.url(), originalUrl, 'theme is not written to the tiling permalink');
  await page.reload({ waitUntil: 'networkidle' });
  assert.equal(await appearance.inputValue(), 'light');
  assert.equal(await isDark(), false, 'explicit preference survives reload');

  await page.emulateMedia({ colorScheme: 'light' });
  await appearance.selectOption('system');
  assert.equal(await page.evaluate(() => localStorage.getItem('tessella-theme')), null);
  await page.emulateMedia({ colorScheme: 'dark' });
  await page.waitForFunction(() => document.documentElement.classList.contains('dark'));
  await appearance.selectOption('dark');
  await page.emulateMedia({ colorScheme: 'light' });
  assert.equal(await isDark(), true, 'explicit choice overrides system changes');

  const second = await context.newPage();
  await second.goto(baseUrl, { waitUntil: 'networkidle' });
  await second.getByRole('combobox', { name: 'Appearance', exact: true }).selectOption('light');
  await page.waitForFunction(() => !document.documentElement.classList.contains('dark'));
  assert.equal(await appearance.inputValue(), 'light', 'other tabs receive preference changes');
  await second.close();

  const marks = await page.evaluate(async base => {
    return Promise.all(['tessella-mark.svg', 'tessella-mark-dark.svg'].map(async name => {
      const response = await fetch(new URL(name, base));
      if (!response.ok) throw new Error(`Failed to load ${name}: ${response.status}`);
      const svg = new DOMParser().parseFromString(await response.text(), 'image/svg+xml');
      if (svg.querySelector('parsererror')) throw new Error(`Invalid SVG: ${name}`);
      return [...svg.querySelectorAll('line, polygon, circle')].map(element => [
        element.tagName,
        ...['x1', 'y1', 'x2', 'y2', 'points', 'cx', 'cy', 'r'].map(attr => element.getAttribute(attr)),
      ]);
    }));
  }, baseUrl);
  assert.ok(marks[0].length > 0, 'Generated logo contains geometry');
  assert.deepEqual(marks[1], marks[0], 'Light and dark marks share the same geometry');

  for (const mode of ['light', 'dark']) {
    await appearance.selectOption(mode);
    const mark = page.locator('.tessella-logo > img:visible');
    await mark.waitFor({ state: 'visible' });
    const markAppearance = await mark.evaluate(async image => {
      await image.decode();
      return { src: image.currentSrc, background: getComputedStyle(image).backgroundColor };
    });
    assert.ok(markAppearance.src.endsWith(mode === 'dark' ? '/tessella-mark-dark.svg' : '/tessella-mark.svg'),
      `${mode} header uses its matching mark`);
    assert.equal(markAppearance.background, 'rgba(0, 0, 0, 0)', `${mode} mark has no background tile`);
    await page.getByRole('button', { name: 'Diagnostics' }).click();
    assert.equal(await page.getByRole('dialog').isVisible(), true);
    await page.keyboard.press('Escape');
    await page.getByRole('dialog').waitFor({ state: 'hidden' });
    const contrast = await page.evaluate(() => {
      const style = getComputedStyle(document.documentElement);
      function rgb(name) {
        const probe = document.createElement('span');
        probe.style.color = `hsl(${style.getPropertyValue(name)})`;
        document.body.append(probe);
        const values = getComputedStyle(probe).color.match(/\d+/g).slice(0, 3).map(Number);
        probe.remove();
        return values.map(value => {
          value /= 255;
          return value <= 0.04045 ? value / 12.92 : ((value + 0.055) / 1.055) ** 2.4;
        });
      }
      function luminance(name) {
        const [r, g, b] = rgb(name);
        return 0.2126 * r + 0.7152 * g + 0.0722 * b;
      }
      return [['--foreground', '--background'], ['--muted-foreground', '--card'],
        ['--primary-foreground', '--primary'], ['--accent-foreground', '--accent'],
        ['--destructive-foreground', '--destructive']].map(([fg, bg]) => {
        const values = [luminance(fg), luminance(bg)].sort((a, b) => b - a);
        return { fg, bg, ratio: (values[0] + 0.05) / (values[1] + 0.05) };
      });
    });
    for (const pair of contrast) {
      assert.ok(pair.ratio >= 4.5, `${mode} ${pair.fg} on ${pair.bg}: ${pair.ratio.toFixed(2)}:1`);
    }
    if (process.env.THEME_SCREENSHOT_DIR) {
      await page.screenshot({ path: `${process.env.THEME_SCREENSHOT_DIR}/${mode}.png` });
    }
  }

  for (const width of [1199, 1200, 1400]) {
    await page.setViewportSize({ width, height: 900 });
    const sizes = await page.evaluate(() => ({
      main: document.querySelector('.tessella-main').getBoundingClientRect().width,
      canvas: document.querySelector('.tessella-canvas-wrapper').getBoundingClientRect().width,
    }));
    assert.ok(sizes.main - sizes.canvas <= 26, `canvas uses the available width at ${width}px`);
    assert.equal(await page.getByRole('button', { name: 'More actions' }).isVisible(), width < 1280,
      `header uses the action menu when inline actions do not fit at ${width}px`);
  }
  assert.equal(await page.getByRole('heading', { name: 'Hexagonal Tiling', exact: true }).isVisible(), true,
    'active tiling identity remains in the header');
  assert.equal(await page.getByRole('button', { name: 'More actions' }).isVisible(), false,
    'wide layouts show actions inline');
  for (const [name, shape] of [
    ['Zoom Level', 'square'],
    ['Rotation', 'triangle'],
    ['Grout Width', 'hexagon'],
  ]) {
    assert.match(await page.getByRole('slider', { name }).getAttribute('class'), new RegExp(`slider-thumb-${shape}`));
  }
  for (const name of ['Rotation', 'Grout Width']) {
    assert.match(
      await page.getByRole('slider', { name, exact: true }).evaluate((thumb) =>
        getComputedStyle(thumb, '::after').clipPath),
      /^polygon\(/,
      `${name} renders its non-square tile silhouette`,
    );
  }
  await page.getByRole('button', { name: 'Animation', exact: true }).click();
  for (const [name, shape] of [
    ['Rotation speed', 'triangle'],
    ['Rotation phase', 'hexagon'],
    ['Color speed', 'square'],
    ['Color phase', 'triangle'],
  ]) {
    assert.match(await page.getByRole('slider', { name }).getAttribute('class'), new RegExp(`slider-thumb-${shape}`));
  }
  await page.getByRole('slider', { name: 'Rotation', exact: true }).focus();
  await page.keyboard.press('ArrowRight');
  assert.equal(await page.getByRole('slider', { name: 'Rotation', exact: true }).getAttribute('aria-valuenow'), '15',
    'tile-shaped thumbs preserve keyboard interaction');
  const zoomThumb = page.getByRole('slider', { name: 'Zoom Level', exact: true });
  await zoomThumb.scrollIntoViewIfNeeded();
  const zoomBeforeDrag = Number(await zoomThumb.getAttribute('aria-valuenow'));
  const thumbBounds = await zoomThumb.boundingBox();
  const trackBounds = await zoomThumb.evaluate((thumb) => {
    const { x, y, width, height } = thumb.parentElement.parentElement.getBoundingClientRect();
    return { x, y, width, height };
  });
  await page.mouse.move(thumbBounds.x + thumbBounds.width / 2, thumbBounds.y + thumbBounds.height / 2);
  await page.mouse.down();
  await page.mouse.move(trackBounds.x + trackBounds.width * 0.8, trackBounds.y + trackBounds.height / 2, { steps: 5 });
  await page.mouse.up();
  assert.ok(Number(await zoomThumb.getAttribute('aria-valuenow')) > zoomBeforeDrag,
    'tile-shaped thumbs preserve pointer dragging');
  await page.getByRole('button', { name: 'About this tiling' }).click();
  const about = page.getByRole('dialog');
  assert.equal(await about.getByText(/Regular hexagons fit together/).isVisible(), true);
  await page.keyboard.press('Escape');
  await about.waitFor({ state: 'hidden' });
  await page.getByRole('button', { name: /^Pattern:/ }).click();
  await page.getByRole('button', { name: /^Penrose Tiling/ }).click();
  assert.match(await page.getByRole('slider', { name: 'Detail Level' }).getAttribute('class'), /slider-thumb-hexagon/,
    'pattern sliders receive stable tile silhouettes');
  await page.getByRole('button', { name: 'About this tiling' }).click();
  assert.equal(await about.getByText(/P3 uses thick and thin rhombi/).isVisible(), true);
  await page.keyboard.press('Escape');
  await about.waitFor({ state: 'hidden' });
  await page.getByRole('combobox', { name: 'Penrose Type' }).click();
  await page.getByRole('option', { name: /P2/ }).click();
  await page.getByRole('button', { name: 'About this tiling' }).click();
  await about.getByText(/P2 uses kites and darts/).waitFor();
  await page.keyboard.press('Escape');
  await about.waitFor({ state: 'hidden' });

  await page.setViewportSize({ width: 390, height: 844 });
  await page.reload({ waitUntil: 'networkidle' });
  assert.equal(await page.getByRole('heading', { name: 'Penrose Tiling', exact: true }).isVisible(), true,
    'active tiling identity remains visible on phones');
  assert.equal(await page.locator('.tessella-toolbar').count(), 0, 'there is no separate toolbar row');
  const moreActions = page.getByRole('button', { name: 'More actions' });
  assert.equal(await moreActions.isVisible(), true, 'narrow layouts collect secondary actions in one menu');
  await moreActions.click();
  assert.equal(await page.getByRole('combobox', { name: 'Appearance' }).isVisible(), true);
  await page.keyboard.press('Escape');
  assert.equal(await moreActions.evaluate(element => document.activeElement === element),
    true, 'Escape closes the action menu and restores focus');
  assert.ok(await canvas.evaluate(element => element.getBoundingClientRect().top <= 110),
    'single responsive header leaves room for the canvas');
  assert.ok(await canvas.evaluate(element => Math.abs(element.getBoundingClientRect().width - innerWidth) < 2));
  await page.setViewportSize({ width: 320, height: 700 });
  await page.reload({ waitUntil: 'networkidle' });
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= document.documentElement.clientWidth), true,
    '320px layout has no horizontal overflow');
  await page.getByRole('button', { name: 'More actions' }).click();
  await page.getByRole('combobox', { name: 'Appearance' }).waitFor();
  await page.keyboard.press('Escape');
  await page.getByRole('button', { name: 'Controls', exact: true }).click();
  assert.equal(await page.getByRole('dialog', { name: 'Controls' }).isVisible(), true);
  assert.equal(await page.getByRole('combobox', { name: 'Appearance', exact: true }).isVisible(), false,
    'appearance stays in the action menu rather than duplicating in Controls');
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= document.documentElement.clientWidth), true);
  if (process.env.THEME_SCREENSHOT_DIR) {
    await page.screenshot({ path: `${process.env.THEME_SCREENSHOT_DIR}/mobile.png` });
  }
  await page.addStyleTag({ content: 'html { font-size: 32px; }' });
  assert.equal(await page.getByRole('dialog', { name: 'Controls' }).evaluate(element =>
    element.scrollWidth <= element.clientWidth), true, 'drawer fits enlarged text');
  await page.getByRole('combobox', { name: 'Color Scheme' }).click();
  await page.getByRole('option', { name: 'Custom Palette' }).click();
  await page.getByRole('button', { name: 'Animation', exact: true }).click();
  await page.getByRole('slider', { name: 'Rotation speed' }).press('Home');
  await page.getByText('1 rotation in 33h 20m').waitFor();
  assert.equal(await page.getByRole('dialog', { name: 'Controls' }).evaluate(element =>
    element.scrollWidth <= element.clientWidth), true, 'expanded controls fit enlarged text');
  console.log('Theme preferences, contrast, canvas preservation, dialogs, and mobile layout passed.');
  await context.close();
} finally {
  await browser?.close();
  server?.kill();
}
