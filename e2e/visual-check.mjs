#!/usr/bin/env node
/**
 * Visual smoke test: boots the dev server, loads the app in headless
 * Chromium, and verifies every tiling pattern renders (non-blank canvas)
 * plus key interactions: pattern parameter changes re-render, far panning
 * never blanks the canvas, and deep zoom-out still fills the viewport.
 *
 * Usage: npm run test:e2e
 * To reuse a running server: E2E_BASE_URL=http://localhost:5000/ npm run test:e2e
 */
import { spawn } from 'child_process';
import fs from 'fs';
import path from 'path';
import { fileURLToPath } from 'url';
import { stripVTControlCharacters } from 'util';
import { chromium } from 'playwright';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PORT = process.env.PORT || 5000;
const configuredBase = process.env.E2E_BASE_URL || `http://localhost:${PORT}/`;
const baseUrl = new URL(configuredBase);
function testUrl(search = '') {
  const result = new URL(baseUrl);
  result.search = search;
  return result.href;
}
const BASE_URL = testUrl();

const PATTERNS = [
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

let failures = 0;
function check(ok, label) {
  console.log(`${ok ? '  ✓' : '  ✗ FAIL'} ${label}`);
  if (!ok) failures++;
}

async function waitForServer(url, server, isReady, timeoutMs = 30000) {
  const start = Date.now();
  while (Date.now() - start < timeoutMs) {
    if (server.exitCode !== null || server.signalCode !== null) return false;
    if (isReady()) {
      try {
        const res = await fetch(url);
        if (res.ok) return true;
      } catch {
        // not up yet
      }
    }
    await new Promise((r) => setTimeout(r, 500));
  }
  return false;
}

/** Sample canvas pixels and measure how much is non-background. */
async function canvasStats(page) {
  return page.evaluate(() => {
    const canvas = document.querySelector('canvas[data-active-renderer="true"]');
    if (!canvas) return null;
    const ctx = canvas.getContext('2d');
    const { width, height } = canvas;
    const data = ctx.getImageData(0, 0, width, height).data;
    let colored = 0;
    let total = 0;
    const colors = new Set();
    for (let i = 0; i < data.length; i += 4 * 97) {
      total++;
      const r = data[i], g = data[i + 1], b = data[i + 2];
      colors.add((r << 16) | (g << 8) | b);
      // Background is #f9fafb / white-ish.
      if (data[i + 3] > 0 && !(r > 240 && g > 240 && b > 240)) colored++;
    }
    return { coloredFraction: colored / total, distinctColors: colors.size };
  });
}

async function selectPattern(page, name) {
  const picker = page.getByRole('button', { name: /^Pattern:/ });
  const alreadySelected = await picker.getByText(name, { exact: true }).count() > 0;
  const canvas = page.locator('canvas[data-active-renderer="true"]');
  const previous = alreadySelected ? null : await canvas.evaluate((element) => element.toDataURL());
  if (await picker.getAttribute('aria-expanded') === 'false') await picker.click();
  await page.getByRole('button', { name: new RegExp(`^${name}`, 'i') }).first().click();
  if (previous !== null) await waitForCanvasChange(page, previous);
}

async function waitForCanvasChange(page, previous) {
  await page.waitForFunction((before) => {
    const canvas = document.querySelector('canvas[data-active-renderer="true"]');
    return canvas instanceof HTMLCanvasElement && canvas.toDataURL() !== before;
  }, previous, { polling: 100, timeout: 10000 });
}

async function canvasFitsContainer(page) {
  return page.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => {
    const bounds = canvas.getBoundingClientRect();
    const container = canvas.parentElement.getBoundingClientRect();
    return Math.abs(bounds.width - container.width) < 2 &&
      Math.abs(bounds.height - container.height) < 2 &&
      Math.abs(canvas.width - bounds.width * devicePixelRatio) < 2 &&
      Math.abs(canvas.height - bounds.height * devicePixelRatio) < 2;
  });
}

async function pageFitsViewport(page) {
  return page.evaluate(() => document.documentElement.scrollHeight === document.documentElement.clientHeight);
}

async function compareSvgToCanvas(page, text, referenceDataUrl) {
  return page.evaluate(async ({ svgText, referenceDataUrl }) => {
    const source = new Image();
    const url = URL.createObjectURL(new Blob([svgText], { type: 'image/svg+xml' }));
    try {
      source.src = url;
      await source.decode();
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      if (source.width !== canvas.width || source.height !== canvas.height) return 0;
      const scratch = document.createElement('canvas');
      scratch.width = source.width;
      scratch.height = source.height;
      const ctx = scratch.getContext('2d');
      ctx.drawImage(source, 0, 0);
      let visible;
      if (referenceDataUrl) {
        const image = new Image();
        image.src = referenceDataUrl;
        await image.decode();
        const reference = document.createElement('canvas');
        reference.width = image.width;
        reference.height = image.height;
        const referenceContext = reference.getContext('2d');
        referenceContext.drawImage(image, 0, 0);
        visible = referenceContext.getImageData(0, 0, image.width, image.height).data;
      } else {
        visible = canvas.getContext('2d').getImageData(0, 0, canvas.width, canvas.height).data;
      }
      const exported = ctx.getImageData(0, 0, source.width, source.height).data;
      let total = 0, matches = 0;
      for (let y = 10; y < source.height; y += 37) {
        for (let x = 10; x < source.width; x += 37) {
          const i = (y * source.width + x) * 4;
          if ([0, 1, 2].every((offset) => Math.abs(visible[i + offset] - exported[i + offset]) <= 8)) matches++;
          total++;
        }
      }
      return matches / total;
    } finally {
      URL.revokeObjectURL(url);
    }
  }, { svgText: text, referenceDataUrl });
}

async function main() {
  const server = process.env.E2E_BASE_URL ? null : spawn(
    process.execPath, ['node_modules/vite/bin/vite.js', '--port', String(PORT), '--strictPort'],
    { cwd: path.join(__dirname, '..'), stdio: ['ignore', 'pipe', 'pipe'] }
  );
  let serverOutput = '';
  server?.stdout.on('data', (data) => { serverOutput += data; });
  server?.stderr.on('data', (data) => { serverOutput += data; });
  let browser;

  try {
    if (server && !(await waitForServer(BASE_URL, server, () => stripVTControlCharacters(serverOutput).includes('Local:')))) {
      throw new Error(`dev server did not start: ${serverOutput}`);
    }
    if (!server && !(await fetch(BASE_URL)).ok) throw new Error(`Existing test server is unavailable: ${BASE_URL}`);

    browser = await chromium.launch(process.env.CHROMIUM_PATH
      ? { executablePath: process.env.CHROMIUM_PATH }
      : {});
    const page = await browser.newPage({
      viewport: { width: 1400, height: 900 },
      permissions: ['clipboard-read', 'clipboard-write'],
    });
    const pageErrors = [];
    page.on('pageerror', (e) => pageErrors.push(e.message));
    const refusalPage = await browser.newPage({ viewport: { width: 2000, height: 1200 } });
    const refusalPageErrors = [];
    refusalPage.on('pageerror', (e) => refusalPageErrors.push(e.message));
    await refusalPage.goto(testUrl('tiling=hexagonal&zoom=0.1&tileSize=10&hexOrientation=flat'), {
      waitUntil: 'domcontentloaded',
    });
    const renderFailure = refusalPage.getByRole('alert');
    await renderFailure.waitFor({ state: 'visible', timeout: 30000 });
    const renderFailureText = await renderFailure.innerText();
    check(renderFailureText.includes('periodic request is invalid or exceeds resource limits') &&
      refusalPageErrors.length === 0,
    'periodic cell-limit refusal is visible without an unhandled page error');
    await refusalPage.close();
    const stalledGpuPage = await browser.newPage({ viewport: { width: 640, height: 480 } });
    await stalledGpuPage.addInitScript(() => {
      Object.defineProperty(navigator, 'gpu', {
        value: { requestAdapter: async () => null },
      });
    });
    await stalledGpuPage.route((url) => url.pathname.endsWith('/lean-wgsl/periodic-square.wgsl'),
      async (route) => {
        await new Promise((resolve) => setTimeout(resolve, 1500));
        await route.fulfill({ status: 404, body: 'missing' });
      });
    await stalledGpuPage.goto(testUrl('tiling=square'), { waitUntil: 'domcontentloaded' });
    await stalledGpuPage.waitForFunction(() => {
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      return canvas instanceof HTMLCanvasElement && canvas.getAttribute('aria-hidden') !== 'true' &&
        canvas.getContext('2d')?.getImageData(
          Math.floor(canvas.width / 2), Math.floor(canvas.height / 2), 1, 1,
        ).data[3] === 255;
    }, undefined, { timeout: 10000 });
    check((await canvasStats(stalledGpuPage)).distinctColors > 2,
      'a stalled WebGPU startup displays a rendered Canvas preview');
    await stalledGpuPage.locator('canvas[aria-hidden="true"][data-active-renderer="true"]')
      .waitFor({ state: 'attached', timeout: 10000 });
    check(true, 'the startup preview hands off to the GPU fallback');
    await stalledGpuPage.close();

    const gpuFallbackPage = await browser.newPage({ viewport: { width: 640, height: 480 } });
    await gpuFallbackPage.addInitScript(() => {
      Object.defineProperty(navigator, 'gpu', { value: { requestAdapter: async () => null } });
      const original = window.setTimeout;
      window.setTimeout = (handler, delay, ...args) =>
        original(handler, delay === 300 ? 5000 : delay, ...args);
    });
    await gpuFallbackPage.route((url) => url.pathname.endsWith('/lean-wgsl/periodic-square.wgsl'), (route) =>
      route.fulfill({ status: 404, body: 'missing' }));
    await gpuFallbackPage.goto(testUrl('tiling=square'), { waitUntil: 'domcontentloaded' });
    await gpuFallbackPage.locator('canvas[aria-hidden="true"][data-active-renderer="true"]')
      .waitFor({ state: 'attached', timeout: 10000 });
    check(await gpuFallbackPage.locator('canvas:not([aria-hidden])').evaluate((canvas) =>
      canvas.getContext('2d')?.getImageData(
        Math.floor(canvas.width / 2), Math.floor(canvas.height / 2), 1, 1,
      ).data[3] === 0), 'a ready GPU fallback does not wait for a second Canvas scene');
    await gpuFallbackPage.close();
    const gpuStartupUrl = new URL(baseUrl);
    gpuStartupUrl.search = 'tiling=penrose&zoom=0.980381327158157&panX=-30.431933984647575&panY=4153.787526725287&colorScheme=monochrome&tileSize=40&rotation=0&penroseType=P3&iterations=4&renderStyle=%7B%22groutColor%22%3A%22%23082f49%22%2C%22groutWidth%22%3A0.12%2C%22gridVisible%22%3Atrue%2C%22gridColor%22%3A%22%23fb23f3%22%2C%22gridWidth%22%3A1.25%7D&motion=%7B%22version%22%3A2%2C%22rotate%22%3Atrue%2C%22colors%22%3A%22staggered%22%2C%22linked%22%3Afalse%2C%22rotationSpeed%22%3A0.01824%2C%22colorSpeed%22%3A1%2C%22rotationPhase%22%3A0.5562286060499996%2C%22colorPhase%22%3A0.7760308333333326%7D&playing=true';
    gpuStartupUrl.searchParams.set('motion', JSON.stringify({ rotate: true, colors: 'staggered', rotationSpeed: 0.01824 }));
    const startupStart = Date.now();
    await page.goto(gpuStartupUrl.href, { waitUntil: 'domcontentloaded' });
    await page.waitForFunction(() => {
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      if (!(canvas instanceof HTMLCanvasElement) || canvas.getAttribute('aria-hidden') === 'true') return false;
      return canvas.getContext('2d')?.getImageData(
        Math.floor(canvas.width / 2), Math.floor(canvas.height / 2), 1, 1,
      ).data[3] === 255;
    });
    await page.waitForFunction(() => {
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      return canvas instanceof HTMLCanvasElement &&
        (canvas.dataset.compositeRenderer === 'webgpu' || canvas.dataset.compositeRenderer === 'webgl2');
    }, undefined, { timeout: 10000 });
    const gpuHandoffMs = Date.now() - startupStart;
    await page.waitForTimeout(2200);
    await page.getByRole('button', { name: 'Diagnostics' }).click();
    const diagnostics = page.getByRole('dialog', { name: 'Renderer diagnostics' });
    const fpsLabel = await diagnostics.locator('.fps-value').innerText();
    await diagnostics.getByRole('button', { name: 'Close', exact: true }).click();
    const autoSavedRenderer = await page.evaluate(() =>
      localStorage.getItem('tessella.renderer.v1'));
    console.log('GPU startup:');
    check(gpuHandoffMs < 8000, `composited GPU frame appears promptly (${gpuHandoffMs}ms)`);
    check(/^\d+ FPS$/.test(fpsLabel), `animation continues producing frames after handoff (${fpsLabel})`);
    check(autoSavedRenderer === null,
      'automatic renderer selection does not save a hidden preference');

    await page.getByRole('button', { name: 'Diagnostics' }).click();
    await diagnostics.getByRole('button', { name: 'Start capture' }).click();
    await page.waitForTimeout(500);
    await diagnostics.getByRole('button', { name: 'Stop capture' }).click();
    await diagnostics.getByText(/^Saved:/).waitFor({ timeout: 10000 });
    const savedPath = (await diagnostics.getByText(/^Saved:/).innerText()).slice('Saved: '.length);
    if (server || process.env.E2E_VERIFY_LOCAL_REPORT === '1') {
      if (!/^tmp\/performance-reports\/tessella-\d+-[0-9a-f-]+\.json$/.test(savedPath)) {
        throw new Error(`Unexpected performance report path: ${savedPath}`);
      }
      const report = JSON.parse(fs.readFileSync(path.join(__dirname, '..', savedPath), 'utf8'));
      check(report.kind === 'tessella-interactive-performance' &&
        report.stopReason === 'manual' && report.events.some((event) => event.kind === 'context'),
      'interactive capture saves a valid report with view context');
      fs.unlinkSync(path.join(__dirname, '..', savedPath));
    }
    await Promise.all([
      page.waitForEvent('load'),
      diagnostics.getByRole('button', { name: 'Capture next startup' }).click(),
    ]);
    await page.getByRole('button', { name: 'Diagnostics' }).click();
    await diagnostics.getByRole('button', { name: 'Stop capture' }).waitFor();
    check(!new URL(page.url()).searchParams.has('perfCapture'), 'startup capture removes its flag from the URL');
    await diagnostics.getByRole('button', { name: 'Stop capture' }).click();
    await diagnostics.getByText(/^Saved:/).waitFor({ timeout: 10000 });
    const startupPath = (await diagnostics.getByText(/^Saved:/).innerText()).slice('Saved: '.length);
    if (server || process.env.E2E_VERIFY_LOCAL_REPORT === '1') {
      if (!/^tmp\/performance-reports\/tessella-\d+-[0-9a-f-]+\.json$/.test(startupPath)) {
        throw new Error(`Unexpected startup report path: ${startupPath}`);
      }
      const report = JSON.parse(fs.readFileSync(path.join(__dirname, '..', startupPath), 'utf8'));
      check(report.mode === 'startup' && report.timingBoundary.includes('before React mount'),
        'startup capture saves its bootstrap boundary');
      fs.unlinkSync(path.join(__dirname, '..', startupPath));
    }
    await page.route('**/__tessella_perf*', (route) => route.abort());
    await diagnostics.getByRole('button', { name: 'Start capture' }).click();
    await diagnostics.getByRole('button', { name: 'Stop capture' }).click();
    await diagnostics.getByText(/Could not save:/).waitFor();
    check(await diagnostics.getByRole('button', { name: 'Download report' }).isVisible(),
      'save failures offer a report download');
    await page.unroute('**/__tessella_perf*');
    await diagnostics.getByRole('button', { name: 'Close', exact: true }).click();
    const endpoint = new URL('/__tessella_perf', baseUrl);
    const forbidden = await fetch(endpoint, {
      method: 'POST',
      headers: { origin: 'https://other.invalid', 'sec-fetch-site': 'cross-site', 'content-type': 'application/json' },
      body: '{}',
    });
    const malformed = await fetch(endpoint, {
      method: 'POST',
      headers: { origin: endpoint.origin, 'sec-fetch-site': 'same-origin', 'content-type': 'application/json' },
      body: '{"schema":1,"kind":"tessella-interactive-performance","events":[]}',
    });
    check(forbidden.status === 403 && malformed.status === 400,
      'performance endpoint rejects cross-origin and malformed reports');

    const selectorUrl = new URL(baseUrl);
    selectorUrl.search = 'tiling=hexagonal&renderer=webgl2';
    await page.evaluate(() => localStorage.setItem('tessella.renderer.v1', 'canvas'));
    await page.goto(selectorUrl.href, { waitUntil: 'domcontentloaded' });
    await page.getByRole('button', { name: 'Diagnostics' }).click();
    const rendererSelect = page.getByLabel('Renderer', { exact: true });
    await rendererSelect.waitFor();
    check(await rendererSelect.inputValue() === 'canvas', 'renderer URL cannot override local preference');
    await rendererSelect.selectOption('webgl2');
    await page.waitForFunction(() => {
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      return canvas instanceof HTMLCanvasElement && canvas.getAttribute('aria-hidden') === 'true';
    });
    await page.waitForFunction(() => !new URLSearchParams(location.search).has('renderer'));
    check(!new URL(page.url()).searchParams.has('renderer'), 'renderer choice is absent from the URL');
    check(await page.evaluate(() => localStorage.getItem('tessella.renderer.v1')) === 'webgl2',
      'renderer selector saves the explicit user choice');
    await rendererSelect.selectOption('auto');
    await page.waitForTimeout(100);
    check(new URL(page.url()).searchParams.has('renderer') === false &&
      await page.evaluate(() => localStorage.getItem('tessella.renderer.v1')) === null,
      'Auto clears both the URL override and the saved choice');
    const rendererDetailsCard = page.getByRole('dialog', { name: 'Renderer diagnostics' });
    await rendererDetailsCard.waitFor();
    const rendererDetailsBounds = await rendererDetailsCard.boundingBox();
    check(await rendererDetailsCard.isVisible() &&
      rendererDetailsBounds.y + rendererDetailsBounds.height <= 900,
    'renderer diagnostics open in a visible dialog');
    await rendererDetailsCard.getByRole('button', { name: 'Close', exact: true }).click();
    await rendererDetailsCard.waitFor({ state: 'hidden' });
    check(!(await rendererDetailsCard.isVisible()), 'renderer diagnostics dialog can be closed');
    check(await page.getByRole('button', { name: 'Diagnostics' }).evaluate((button) =>
      document.activeElement === button), 'diagnostics restores focus to its toolbar button');
    await page.evaluate(() => {
      const url = new URL(location.href);
      url.searchParams.delete('renderer');
      history.replaceState(history.state, '', url.href);
    });

    const idleGpuLossUrl = new URL(baseUrl);
    idleGpuLossUrl.search = 'tiling=square';
    await page.evaluate(() => localStorage.setItem('tessella.renderer.v1', 'webgl2'));
    await page.goto(idleGpuLossUrl.href, { waitUntil: 'domcontentloaded' });
    await page.locator('canvas[aria-hidden="true"][data-active-renderer="true"]').waitFor({
      state: 'attached', timeout: 10000,
    });
    const contextLost = await page.locator(
      'canvas[aria-hidden="true"][data-active-renderer="true"]',
    ).evaluate((canvas) => {
      const context = canvas.getContext('webgl2');
      const extension = context?.getExtension('WEBGL_lose_context');
      extension?.loseContext();
      return Boolean(extension);
    });
    check(contextLost, 'test can simulate a WebGL device loss');
    await page.waitForFunction(() => {
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      return canvas instanceof HTMLCanvasElement && canvas.getAttribute('aria-hidden') !== 'true';
    });
    await page.waitForFunction(() => {
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      return canvas instanceof HTMLCanvasElement && canvas.getContext('2d')?.getImageData(
        Math.floor(canvas.width / 2), Math.floor(canvas.height / 2), 1, 1,
      ).data[3] === 255;
    });
    check(await page.locator('canvas[data-active-renderer="true"]').evaluate((canvas) =>
      canvas.getContext('2d')?.getImageData(
        Math.floor(canvas.width / 2), Math.floor(canvas.height / 2), 1, 1,
      ).data[3] === 255), 'idle GPU loss immediately reveals a rendered Canvas fallback');
    const fallbackStatus = page.getByRole('status').filter({ hasText: 'CANVAS fallback' });
    await fallbackStatus.waitFor();
    check(await fallbackStatus.isVisible(), 'GPU fallback remains visible outside diagnostics');
    await page.getByRole('button', { name: 'Diagnostics' }).click();
    check((await diagnostics.locator('dt').filter({ hasText: /^Fallback$/ }).locator('+ dd').innerText()).trim().length > 0,
      'diagnostics explain the renderer fallback');
    await page.keyboard.press('Escape');
    await diagnostics.waitFor({ state: 'hidden' });
    check(await page.getByRole('button', { name: 'Diagnostics' }).evaluate((button) =>
      document.activeElement === button), 'Escape closes diagnostics and restores focus');

    await page.evaluate(() => localStorage.setItem('tessella.renderer.v1', 'canvas'));
    await page.goto(BASE_URL, { waitUntil: 'networkidle' });
    await page.waitForTimeout(1500);
    check(new URL(page.url()).search === '', 'default view leaves the URL empty');

    console.log('Sidebar and fullscreen:');
    check(await pageFitsViewport(page), 'page does not scroll vertically');
    check(await page.locator('aside').evaluate((sidebar) => {
      sidebar.scrollTop = sidebar.scrollHeight;
      return sidebar.scrollHeight > sidebar.clientHeight && sidebar.scrollTop > 0;
    }), 'long sidebar scrolls independently');
    await page.locator('aside').evaluate((sidebar) => { sidebar.scrollTop = 0; });
    await page.getByTitle('Hide Sidebar').click();
    await page.waitForTimeout(600);
    check(await page.locator('aside').evaluate((sidebar) => sidebar.inert), 'hidden sidebar controls are not keyboard-focusable');
    check(await canvasFitsContainer(page), 'canvas fills the expanded area when the sidebar is hidden');
    check(await pageFitsViewport(page), 'page remains within viewport with sidebar hidden');
    check((await canvasStats(page)).coloredFraction > 0.5, 'expanded canvas is rendered');
    await page.getByTitle('Show Sidebar').click();
    await page.waitForTimeout(600);
    check(!(await page.locator('aside').evaluate((sidebar) => sidebar.inert)), 'shown sidebar controls are available again');
    check(await canvasFitsContainer(page), 'canvas fits again when the sidebar is shown');
    const viewControls = page.getByRole('group', { name: 'View controls' });
    const viewLabels = await viewControls.locator('button').evaluateAll((buttons) =>
      buttons.map((button) => button.getAttribute('aria-label')));
    check(JSON.stringify(viewLabels) === JSON.stringify(['Zoom Out', 'Zoom In', 'Fit to Screen', 'Toggle Fullscreen']),
      'view controls group zoom, fit and fullscreen in order');
    check(await viewControls.getByTitle('Fit to Screen').locator('svg.lucide-crosshair').count() === 1 &&
      await viewControls.getByTitle('Toggle Fullscreen').locator('svg.lucide-maximize').count() === 1,
      'fit and fullscreen use distinct icons');
    check(await viewControls.getByLabel('Zoom level 100%').isVisible(), 'zoom level is visible beside view controls');
    check(await page.locator('.canvas-status-bar').count() === 0, 'floating status bar is removed');
    await viewControls.getByTitle('Zoom In').click();
    check(await viewControls.getByLabel('Zoom level 120%').isVisible(), 'zoom level updates after zooming');
    await viewControls.getByTitle('Fit to Screen').click();
    check(await viewControls.getByLabel('Zoom level 100%').isVisible(), 'fit restores the displayed zoom level');
    await page.getByTitle('Toggle Fullscreen').click();
    await page.waitForTimeout(600);
    check(await page.evaluate(() => !!document.fullscreenElement), 'canvas enters fullscreen');
    check(await canvasFitsContainer(page), 'canvas fills fullscreen');
    check((await canvasStats(page)).coloredFraction > 0.5, 'fullscreen canvas is rendered');
    check(await page.getByTitle('Exit Fullscreen').isVisible(), 'fullscreen has an accessible exit control');
    check(await page.locator('canvas').first().evaluate((canvas) => document.activeElement === canvas),
      'fullscreen focuses the canvas so idle controls can fade');
    await page.waitForTimeout(3200);
    check(await page.locator('[data-fullscreen-controls]').getAttribute('data-fullscreen-controls') === 'hidden',
      'fullscreen controls fade after three seconds idle');
    const controlsHidden = await page.waitForFunction(() =>
      document.querySelector('[data-fullscreen-controls]')?.classList.contains('fullscreen-controls-hidden'),
    undefined, { timeout: 5000 }).then(() => true, () => false);
    check(controlsHidden, 'fullscreen cursor hides with the controls');
    await page.mouse.move(20, 20);
    await page.waitForTimeout(250);
    check(await page.locator('[data-fullscreen-controls]').getAttribute('data-fullscreen-controls') === 'visible',
      'mouse movement reveals fullscreen controls');
    await page.getByTitle('Exit Fullscreen').focus();
    await page.waitForTimeout(3200);
    check(await page.locator('[data-fullscreen-controls]').getAttribute('data-fullscreen-controls') === 'visible',
      'fullscreen controls stay visible while keyboard-focused');
    await page.locator('canvas').first().click({ position: { x: 30, y: 100 } });
    await page.waitForTimeout(3200);
    check(await page.locator('[data-fullscreen-controls]').getAttribute('data-fullscreen-controls') === 'hidden',
      'clicking the canvas clears focus and resumes idle fading');
    await page.locator('canvas').first().hover({ position: { x: 30, y: 100 } });
    await page.mouse.down();
    await page.waitForTimeout(3200);
    const cursorHidden = await page.waitForFunction(() => {
      const canvas = document.querySelector('canvas');
      return canvas && getComputedStyle(canvas).cursor === 'none';
    }, undefined, { timeout: 5000 }).then(() => true, () => false);
    check(cursorHidden, 'fullscreen cursor remains hidden while panning after idle');
    await page.mouse.up();
    await page.mouse.move(30, 30);
    await page.evaluate(() => {
      document.exitFullscreen = () => Promise.reject(new Error('Exit denied for test'));
    });
    await page.getByTitle('Exit Fullscreen').click();
    const fullscreenError = page.getByRole('alert').filter({ hasText: 'Exit denied for test' });
    await fullscreenError.waitFor();
    check(await fullscreenError.isVisible(), 'fullscreen exit failures are visible in fullscreen');
    await page.evaluate(() => { delete document.exitFullscreen; });
    await page.getByTitle('Exit Fullscreen').click();
    await page.waitForTimeout(600);
    check(await page.evaluate(() => !document.fullscreenElement), 'exit button leaves fullscreen');
    check(await page.getByTitle('Toggle Fullscreen').evaluate((button) => document.activeElement === button), 'focus returns after fullscreen');
    await page.getByTitle('Toggle Fullscreen').click();
    await page.waitForTimeout(600);
    await page.keyboard.press('Escape');
    await page.waitForTimeout(600);
    const exitedWithEscape = await page.evaluate(() => !document.fullscreenElement);
    check(exitedWithEscape, 'Escape exits fullscreen');
    if (!exitedWithEscape) await page.evaluate(() => document.exitFullscreen());
    await page.waitForTimeout(600);
    check(await canvasFitsContainer(page), 'canvas fits the normal layout after fullscreen');
    check((await canvasStats(page)).coloredFraction > 0.5, 'normal canvas is rendered after fullscreen');
    await page.evaluate(() => {
      document.querySelector('.tessella-canvas-wrapper').requestFullscreen = () => Promise.reject(new Error('Fullscreen denied for test'));
    });
    await page.getByTitle('Toggle Fullscreen').click();
    check(await page.getByText('Unable to change fullscreen', { exact: true }).isVisible(), 'fullscreen failures are reported');
    await page.evaluate(() => {
      delete document.querySelector('.tessella-canvas-wrapper').requestFullscreen;
    });
    await page.getByRole('button', { name: 'View', exact: true }).click();
    await page.getByRole('slider', { name: 'Zoom Level' }).waitFor({ state: 'hidden' });
    check(!(await page.getByRole('slider', { name: 'Zoom Level' }).isVisible()), 'view controls can be collapsed');
    await page.getByRole('button', { name: 'View', exact: true }).click();
    check(await page.getByRole('slider', { name: 'Zoom Level' }).isVisible(), 'view controls can be reopened');
    const sectionNames = await page.locator('aside').getByRole('button').allTextContents();
    const sectionPositions = ['View', 'Appearance', 'Animation', 'Advanced Geometry', 'Export & Share']
      .map((name) => sectionNames.findIndex((text) => text.trim() === name));
    check(sectionPositions.every((position, index) => position >= 0 &&
      (index === 0 || position > sectionPositions[index - 1])), 'sidebar groups view, appearance and animation controls');

    console.log('Shareable links:');
    await selectPattern(page, 'Square Tiling');
    check(await page.getByRole('button', { name: /^Pattern: Square Tiling/ }).getAttribute('aria-expanded') === 'false',
      'pattern picker closes after selection');
    check(await page.getByRole('button', { name: /^Pattern: Square Tiling/ }).evaluate((button) => document.activeElement === button),
      'pattern picker receives focus after selection');
    check(!(await page.getByRole('heading', { name: 'Pattern Options' }).isVisible()), 'patterns without options have no empty options section');
    await page.waitForFunction(() => new URLSearchParams(location.search).get('tiling') === 'square');
    check(true, 'changing a control updates the address bar');
    await page.goto(testUrl('tiling=hexagonal&hexOrientation=flat&zoom=1.5&panX=42&panY=-17&colorScheme=sunset&other=keep'), { waitUntil: 'networkidle' });
    await page.waitForTimeout(1200);
    const originalCanvas = await page.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    await page.getByRole('button', { name: 'Copy Link' }).click();
    const copied = await page.evaluate(() => navigator.clipboard.readText());
    check(new URL(copied).searchParams.get('other') === 'keep', 'copy preserves unrelated parameters');
    check(copied === page.url(), 'Copy Link matches the address bar');
    await page.goto(copied, { waitUntil: 'networkidle' });
    await page.waitForTimeout(1200);
    const restoredCanvas = await page.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    check(originalCanvas === restoredCanvas, 'copied link restores the same canvas at the same viewport size');
    await page.getByTitle('Zoom In').click();
    await page.getByRole('button', { name: 'Copy Link' }).click();
    const immediateCopy = await page.evaluate(() => navigator.clipboard.readText());
    check(immediateCopy === page.url() &&
      Math.abs(Number(new URL(immediateCopy).searchParams.get('zoom')) - 1.8) < 1e-10,
    'Copy Link synchronizes a just-changed view with the address');
    await page.evaluate(() => {
      history.pushState(null, '', '?tiling=square');
      window.dispatchEvent(new PopStateEvent('popstate'));
    });
    await page.getByRole('heading', { name: 'Square Tiling', exact: true }).waitFor();
    await page.goBack();
    await page.getByRole('heading', { name: 'Hexagonal Tiling', exact: true }).waitFor();
    check(true, 'same-document browser back restores previous link');
    await page.goto(testUrl('tiling=square&zoom=bad'), { waitUntil: 'networkidle' });
    check(await page.getByText('Some link settings were invalid', { exact: true }).isVisible(), 'invalid values produce a warning');
    check(await page.getByRole('heading', { name: 'Square Tiling', exact: true }).isVisible(), 'valid settings still apply');
    await page.goBack({ waitUntil: 'networkidle' });
    await page.waitForTimeout(1200);
    check(await page.getByRole('heading', { name: 'Hexagonal Tiling', exact: true }).isVisible(), 'browser back restores previous link');
    console.log('Rotation center:');
    const rotationPage = await browser.newPage({ viewport: { width: 900, height: 600 } });
    rotationPage.on('pageerror', (error) => pageErrors.push(error.message));
    await rotationPage.addInitScript(() => localStorage.setItem('tessella.renderer.v1', 'canvas'));
    await rotationPage.goto(testUrl('panX=150&panY=80&rotation=90&colorScheme=sunset'), { waitUntil: 'networkidle' });
    await rotationPage.waitForTimeout(500);
    async function checkRotationSvg(center) {
      await rotationPage.getByRole('button', { name: 'Export Image' }).click();
      await rotationPage.getByRole('combobox', { name: 'Export Format' }).click();
      await rotationPage.getByRole('option', { name: /SVG/ }).click();
      await rotationPage.getByRole('combobox', { name: 'Export Size' }).click();
      await rotationPage.getByRole('option', { name: /Current Canvas/ }).click();
      const download = rotationPage.waitForEvent('download');
      await rotationPage.getByRole('button', { name: 'Download' }).click();
      const svg = fs.readFileSync(await (await download).path(), 'utf8');
      const match = await compareSvgToCanvas(rotationPage, svg);
      check(match > 0.9, `${center} rotation SVG matches the canvas (${Math.round(match * 100)}% sampled pixels)`);
    }
    await checkRotationSvg('pattern-centered');
    const beforePivotSwitch = await rotationPage.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    await rotationPage.getByRole('button', { name: 'Animation', exact: true }).click();
    const centerSelect = rotationPage.getByRole('combobox', { name: 'Rotation center' });
    check((await centerSelect.innerText()).includes('Pattern center'), 'pattern center is the default');
    await centerSelect.click();
    await rotationPage.getByRole('option', { name: 'View center' }).click();
    await rotationPage.waitForTimeout(500);
    const switchMatch = await rotationPage.evaluate(async (before) => {
      const current = document.querySelector('canvas[data-active-renderer="true"]');
      const image = new Image();
      image.src = before;
      await image.decode();
      const scratch = document.createElement('canvas');
      scratch.width = image.width;
      scratch.height = image.height;
      const ctx = scratch.getContext('2d');
      ctx.drawImage(image, 0, 0);
      const oldPixels = ctx.getImageData(0, 0, image.width, image.height).data;
      const newPixels = current.getContext('2d').getImageData(0, 0, current.width, current.height).data;
      let total = 0, matches = 0;
      for (let i = 0; i < oldPixels.length; i += 4 * 97) {
        total++;
        if ([0, 1, 2].every((c) => Math.abs(oldPixels[i + c] - newPixels[i + c]) <= 8)) matches++;
      }
      return matches / total;
    }, beforePivotSwitch);
    check(switchMatch > 0.99, `changing rotation center preserves the view (${Math.round(switchMatch * 100)}% sampled pixels)`);
    check(new URL(rotationPage.url()).searchParams.get('rotationCenter') === 'view', 'nondefault rotation center is shared');
    await checkRotationSvg('view-centered');
    const sharedPivot = rotationPage.url();
    const beforeReload = await rotationPage.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    await rotationPage.goto(sharedPivot, { waitUntil: 'networkidle' });
    await rotationPage.waitForTimeout(500);
    check(beforeReload === await rotationPage.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL()),
      'shared rotation center restores the same view');
    await rotationPage.goto(testUrl(`tiling=square&panX=150&panY=80&motion=${encodeURIComponent(JSON.stringify({ rotate: true }))}&playing=true`), { waitUntil: 'networkidle' });
    await rotationPage.getByRole('button', { name: 'Animation', exact: true }).click();
    await centerSelect.click();
    await rotationPage.getByRole('option', { name: 'View center' }).click();
    await rotationPage.getByRole('button', { name: 'Pause animation' }).waitFor({ state: 'visible' });
    check(true, 'changing rotation center does not stop playback');
    const switchedFrame = await rotationPage.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    await rotationPage.waitForFunction((previous) =>
      document.querySelector('canvas[data-active-renderer="true"]').toDataURL() !== previous, switchedFrame);
    check(true, 'animation continues after changing rotation center');
    await rotationPage.goto(testUrl(`tiling=square&panX=1000000&motion=${encodeURIComponent(JSON.stringify({ rotate: true }))}&playing=true`), { waitUntil: 'networkidle' });
    const farFrame = await rotationPage.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    await rotationPage.waitForFunction((previous) =>
      document.querySelector('canvas[data-active-renderer="true"]').toDataURL() !== previous, farFrame);
    await rotationPage.waitForTimeout(1000);
    check((await canvasStats(rotationPage)).coloredFraction > 0.5, 'far-panned pattern-center animation stays rendered');
    await rotationPage.close();

    const rebuildPage = await browser.newPage({ viewport: { width: 900, height: 600 } });
    rebuildPage.on('pageerror', (error) => pageErrors.push(error.message));
    await rebuildPage.addInitScript(() => {
      localStorage.setItem('tessella.renderer.v1', 'webgl2');
      const OriginalWorker = window.Worker;
      window.pendingGeometryJobs = [];
      window.completedGeometryJobs = 0;
      window.failGeometryJob = false;
      window.passGeometryJobs = 1;
      window.Worker = class extends OriginalWorker {
        constructor(...args) {
          super(...args);
          this.addEventListener('message', () => window.completedGeometryJobs++);
        }
        postMessage(message) {
          if (window.failGeometryJob) throw new Error('Simulated geometry worker failure');
          if (window.passGeometryJobs > 0) {
            window.passGeometryJobs--;
            return super.postMessage(message);
          }
          window.pendingGeometryJobs.push(() => super.postMessage(message));
        }
      };
    });
    await rebuildPage.goto(testUrl(`tiling=truncated-square&truncationLevel=0.3&panX=1200&panY=-500&zoom=0.5&motion=${encodeURIComponent(JSON.stringify({ rotate: true, rotationSpeed: 0.3 }))}&playing=true`), { waitUntil: 'domcontentloaded' });
    const gpuCanvas = rebuildPage.locator('canvas[data-active-renderer="true"][aria-hidden="true"]');
    await gpuCanvas.waitFor({ state: 'attached', timeout: 60000 });
    const startupJobs = await rebuildPage.evaluate(() => window.completedGeometryJobs);
    check(startupJobs === 1, 'the first GPU scene is prepared in the geometry worker');
    await rebuildPage.waitForFunction(() => window.pendingGeometryJobs.length > 0);
    const beforeRebuild = await gpuCanvas.screenshot();
    await rebuildPage.waitForTimeout(500);
    const duringRebuild = await gpuCanvas.screenshot();
    check(!beforeRebuild.equals(duringRebuild) && await rebuildPage.evaluate((jobs) => window.completedGeometryJobs === jobs, startupJobs),
      'GPU animation keeps moving within covered bounds while geometry preparation is delayed');
    await rebuildPage.evaluate(() => window.pendingGeometryJobs.shift()());
    await rebuildPage.waitForFunction((jobs) => window.completedGeometryJobs > jobs, startupJobs);
    check(await gpuCanvas.count() === 1, 'GPU renderer remains active after the geometry rebuild');
    await rebuildPage.evaluate(() => {
      window.failGeometryJob = true;
      while (window.pendingGeometryJobs.length) window.pendingGeometryJobs.shift()();
    });
    await rebuildPage.getByRole('status').filter({ hasText: 'CANVAS fallback' }).waitFor({ state: 'visible', timeout: 30000 });
    await rebuildPage.getByRole('button', { name: 'More actions' }).click();
    await rebuildPage.getByRole('button', { name: 'Diagnostics' }).click();
    check(await rebuildPage.getByRole('dialog').getByText(/Simulated geometry worker failure/).isVisible(),
      'geometry worker failures produce a visible renderer fallback');
    await rebuildPage.close();

    console.log('Controls and export:');
    await selectPattern(page, 'Hexagonal Tiling');
    const zoomValue = () => page.getByRole('slider', { name: 'Zoom Level', exact: true }).getAttribute('aria-valuenow').then(Number);
    const wheelCanvas = page.locator('canvas[tabindex="-1"]');
    const initialWheelZoom = await zoomValue();
    await wheelCanvas.dispatchEvent('wheel', { deltaY: -100 });
    await page.waitForFunction((value) => Number(document.querySelector('[aria-label="Zoom Level"]')?.getAttribute('aria-valuenow')) > value, initialWheelZoom);
    check(Math.abs(await zoomValue() - initialWheelZoom * 1.1) < 1e-6, 'plain wheel zooms over the canvas');
    const plainWheelZoom = await zoomValue();
    await wheelCanvas.dispatchEvent('wheel', { deltaY: 100, ctrlKey: true });
    await page.waitForFunction((value) => Number(document.querySelector('[aria-label="Zoom Level"]')?.getAttribute('aria-valuenow')) < value, plainWheelZoom);
    check(Math.abs(await zoomValue() - plainWheelZoom * 0.9) < 1e-6, 'Ctrl+wheel retains the same zoom direction');
    const beforeHorizontalWheel = await zoomValue();
    await wheelCanvas.dispatchEvent('wheel', { deltaX: 100, deltaY: 0 });
    await page.locator('aside').dispatchEvent('wheel', { deltaY: -100 });
    check(await zoomValue() === beforeHorizontalWheel, 'horizontal and sidebar wheel events do not zoom the canvas');
    await page.getByRole('button', { name: 'Reset View', exact: true }).click();
    check(await page.getByRole('heading', { name: 'Pattern Options' }).isVisible(), 'pattern options appear for adjustable patterns');
    const zoom = page.getByRole('slider', { name: 'Zoom Level' });
    await zoom.focus();
    await page.keyboard.press('ArrowRight');
    check(Number(await zoom.getAttribute('aria-valuenow')) > 1, 'zoom slider works with the keyboard');
    const advancedGeometry = page.getByRole('button', { name: 'Advanced Geometry' });
    check(await advancedGeometry.getAttribute('aria-expanded') === 'false', 'advanced geometry is collapsed by default');
    check(!(await page.getByRole('slider', { name: 'Tile Size' }).isVisible()), 'tile size is hidden until advanced geometry is opened');
    await advancedGeometry.click();
    check(await page.getByText("Changes the generated pattern's scale. Use Zoom to explore without changing its geometry.").isVisible(),
      'advanced geometry explains tile size and zoom');
    const zoomBeforeTileSize = await zoom.getAttribute('aria-valuenow');
    for (const name of ['Tile Size', 'Rotation', 'Grout Width']) {
      const slider = page.getByRole('slider', { name });
      const before = Number(await slider.getAttribute('aria-valuenow'));
      await slider.focus();
      await page.keyboard.press('ArrowRight');
      check(Number(await slider.getAttribute('aria-valuenow')) > before, `${name} slider works with the keyboard`);
    }
    const tileSize = await page.getByRole('slider', { name: 'Tile Size' }).getAttribute('aria-valuenow');
    check(await zoom.getAttribute('aria-valuenow') === zoomBeforeTileSize, 'changing tile size does not change zoom');
    const grid = page.getByRole('checkbox', { name: 'Show Grid Lines' });
    await page.getByRole('button', { name: 'Diagnostics' }).click();
    const forceRendererSelect = page.getByLabel('Renderer', { exact: true });
    await forceRendererSelect.selectOption('webgl2');
    await diagnostics.getByRole('button', { name: 'Close', exact: true }).click();
    await page.locator('canvas[data-active-renderer="true"][aria-hidden="true"]').waitFor({
      state: 'attached', timeout: 10000,
    });
    await page.evaluate(() => {
      window.__rendererFlips = [];
      const observer = new MutationObserver(() => {
        const active = document.querySelector('canvas[data-active-renderer="true"]');
        window.__rendererFlips.push(active?.getAttribute('aria-hidden') === 'true'
          ? active.className.includes('block') ? 'gpu' : 'canvas'
          : 'canvas');
      });
      observer.observe(document.querySelector('.tessella-app'), {
        subtree: true, attributes: true, attributeFilter: ['data-active-renderer', 'class'],
      });
      window.__rendererFlipObserver = observer;
    });
    await grid.uncheck();
    check(!(await grid.isChecked()), 'grid lines can be turned off');
    await grid.check();
    await page.waitForTimeout(300);
    const rendererFlips = await page.evaluate(() => {
      window.__rendererFlipObserver?.disconnect();
      return window.__rendererFlips ?? [];
    });
    check(!rendererFlips.includes('canvas'),
      'existing GPU frame stays visible while grid geometry rebuilds');
    await page.getByRole('button', { name: 'Diagnostics' }).click();
    await forceRendererSelect.selectOption('canvas');
    await diagnostics.getByRole('button', { name: 'Close', exact: true }).click();
    await page.waitForTimeout(300);
    const gridWidth = page.getByRole('slider', { name: 'Grid Width' });
    const gridWidthBefore = Number(await gridWidth.getAttribute('aria-valuenow'));
    await gridWidth.focus();
    await page.keyboard.press('ArrowRight');
    check(Number(await gridWidth.getAttribute('aria-valuenow')) > gridWidthBefore, 'grid width can be changed');
    await page.getByLabel('Grout Color').fill('#14213d');
    await page.getByLabel('Grid Color').fill('#fca311');
    check(await page.getByLabel('Grout Color').inputValue() === '#14213d', 'grout color can be changed');
    check(await page.getByLabel('Grid Color').inputValue() === '#fca311', 'grid color can be changed');
    await page.getByRole('combobox', { name: 'Color Scheme' }).click();
    await page.getByRole('option', { name: 'Sunset' }).click();
    check((await page.getByRole('combobox', { name: 'Color Scheme' }).innerText()).includes('Sunset'), 'color scheme can be selected');
    await page.getByRole('combobox', { name: 'Hexagon Orientation' }).click();
    await page.getByRole('option', { name: 'Flat Top' }).click();
    check((await page.getByRole('combobox', { name: 'Hexagon Orientation' }).innerText()).includes('Flat Top'), 'pattern-specific option can be selected');
    await page.getByRole('button', { name: 'Inspect geometry' }).click();
    const inspectionDialog = page.getByRole('dialog', { name: 'Geometry inspection' });
    await inspectionDialog.waitFor();
    await inspectionDialog.getByText(/points sampled/).waitFor();
    check(await inspectionDialog.getByText(/points sampled/).isVisible(), 'geometry inspector reports sampled diagnostics');
    await inspectionDialog.getByRole('button', { name: 'Copy JSON report' }).click();
    const inspectionJson = await page.evaluate(() => navigator.clipboard.readText());
    check(JSON.parse(inspectionJson).schemaVersion === 1, 'geometry inspector copies a versioned JSON report');
    check(await inspectionDialog.getByRole('status').filter({ hasText: 'JSON report copied' }).isVisible(),
      'geometry inspector confirms successful copying');
    await page.keyboard.press('Escape');
    await page.waitForTimeout(400);
    const viewBeforeRandomize = await page.evaluate(() => {
      const p = new URLSearchParams(location.search);
      return { zoom: p.get('zoom'), panX: p.get('panX'), panY: p.get('panY') };
    });
    await page.getByRole('button', { name: 'Randomize Pattern & Colors' }).click();
    check((await page.getByRole('combobox', { name: 'Color Scheme' }).innerText()) !== 'Sunset', 'Randomize changes the color scheme');
    check((await page.getByRole('combobox', { name: 'Hexagon Orientation' }).innerText()).includes('Pointy'), 'Randomize changes the current pattern setting');
    await page.waitForTimeout(400);
    const afterRandomize = await page.evaluate(() => {
      const p = new URLSearchParams(location.search);
      return { tiling: p.get('tiling'), zoom: p.get('zoom'), panX: p.get('panX'), panY: p.get('panY') };
    });
    check(afterRandomize.tiling === null && afterRandomize.zoom === viewBeforeRandomize.zoom &&
      afterRandomize.panX === viewBeforeRandomize.panX && afterRandomize.panY === viewBeforeRandomize.panY,
    'Randomize retains the tiling and view');
    await page.getByRole('button', { name: 'Reset View' }).click();
    await page.waitForTimeout(400);
    check(await page.evaluate(() => {
      const p = new URLSearchParams(location.search);
      return !p.has('zoom') && !p.has('panX') && !p.has('panY') && !p.has('rotation');
    }), 'Reset View restores the view');
    check(await page.getByRole('slider', { name: 'Tile Size' }).getAttribute('aria-valuenow') === tileSize,
      'Reset View preserves tile size');
    await page.getByRole('button', { name: 'Export Image' }).click();
    check(await page.getByRole('slider', { name: 'Quality' }).isVisible(), 'export quality has an accessible name');
    await page.getByRole('combobox', { name: 'Export Size' }).click();
    await page.getByRole('option', { name: 'Custom Size' }).click();
    await page.getByRole('spinbutton', { name: 'Width' }).fill('300');
    await page.getByRole('spinbutton', { name: 'Height' }).fill('200');
    const downloadPromise = page.waitForEvent('download');
    await page.getByRole('button', { name: 'Download' }).click();
    const download = await downloadPromise;
    const png = fs.readFileSync(await download.path());
    check(png.subarray(0, 8).equals(Buffer.from([137, 80, 78, 71, 13, 10, 26, 10])) &&
      png.readUInt32BE(16) === 300 && png.readUInt32BE(20) === 200,
    'PNG export downloads the requested dimensions');
    await page.getByRole('button', { name: 'Export Image' }).click();
    await page.getByRole('combobox', { name: 'Export Format' }).click();
    await page.getByRole('option', { name: /SVG/ }).click();
    const svgDownload = page.waitForEvent('download');
    await page.getByRole('button', { name: 'Download' }).click();
    const svgText = fs.readFileSync(await (await svgDownload).path(), 'utf8');
    const svgInfo = await page.evaluate((text) => {
      const svg = new DOMParser().parseFromString(text, 'image/svg+xml');
      return {
        width: svg.documentElement.getAttribute('width'),
        height: svg.documentElement.getAttribute('height'),
        polygons: svg.querySelectorAll('polygon').length,
        images: svg.querySelectorAll('image').length,
        errors: svg.querySelectorAll('parsererror').length,
      };
    }, svgText);
    check(svgInfo.width === '300' && svgInfo.height === '200' && svgInfo.polygons > 0 &&
      svgInfo.images === 0 && svgInfo.errors === 0,
    'SVG export contains vector tiles, not an embedded image');
    await page.getByRole('button', { name: 'Export Image' }).click();
    await page.getByRole('combobox', { name: 'Export Format' }).click();
    await page.getByRole('option', { name: /JPEG/ }).click();
    const quality = page.getByRole('slider', { name: 'Quality' });
    await quality.focus();
    await page.keyboard.press('ArrowLeft');
    check(Number(await quality.getAttribute('aria-valuenow')) < 0.9, 'export quality works with the keyboard');
    const jpegDownload = page.waitForEvent('download');
    await page.getByRole('button', { name: 'Download' }).click();
    const jpeg = fs.readFileSync(await (await jpegDownload).path());
    check(jpeg[0] === 0xff && jpeg[1] === 0xd8 && jpeg[2] === 0xff, 'JPEG export downloads a JPEG image');
    await page.getByRole('button', { name: 'Export Image' }).click();
    await page.getByRole('button', { name: 'Cancel' }).click();
    await page.getByRole('dialog').waitFor({ state: 'hidden' });
    check(!(await page.getByRole('dialog').isVisible()), 'export can be cancelled');
    await selectPattern(page, 'Triangular Tiling');
    await page.getByRole('combobox', { name: 'Triangle Type' }).click();
    await page.getByRole('option', { name: /Scalene/ }).click();
    check((await page.getByRole('combobox', { name: 'Triangle Type' }).innerText()).includes('Scalene'), 'triangle shape can be selected');
    await selectPattern(page, 'Snub Hexagonal');
    await page.getByRole('combobox', { name: 'Handedness' }).click();
    await page.getByRole('option', { name: /Left-handed/ }).click();
    check((await page.getByRole('combobox', { name: 'Handedness' }).innerText()).includes('Left-handed'), 'snub handedness can be selected');
    await selectPattern(page, 'Truncated Square');
    const truncation = page.getByRole('slider', { name: 'Truncation Level' });
    await truncation.focus();
    await page.keyboard.press('ArrowLeft');
    check(Number(await truncation.getAttribute('aria-valuenow')) < 1, 'truncation slider works with the keyboard');
    await selectPattern(page, 'Ammann-Beenker');
    const construction = page.getByRole('combobox', { name: 'Construction' });
    const phason = page.getByRole('slider', { name: 'Phason X' });
    check((await construction.innerText()).includes('Cut and project') && await phason.isVisible(),
      'Ammann-Beenker defaults to cut and project with phason controls');
    const beforePhason = await page.locator('canvas[data-active-renderer="true"]')
      .evaluate((canvas) => canvas.toDataURL());
    await phason.focus();
    for (let i = 0; i < 10; i++) await page.keyboard.press('ArrowRight');
    await waitForCanvasChange(page, beforePhason);
    await page.waitForFunction(() => new URL(location.href).searchParams.get('phasonX') === '1000');
    check(Number(await phason.getAttribute('aria-valuenow')) === 1000, 'phason slider updates the canvas and permalink');
    const phasonUrl = page.url();
    await page.goto(phasonUrl, { waitUntil: 'networkidle' });
    check(Number(await page.getByRole('slider', { name: 'Phason X' }).getAttribute('aria-valuenow')) === 1000,
      'shared phason setting is restored');
    await page.getByRole('combobox', { name: 'Construction' }).click();
    await page.getByRole('option', { name: 'Multigrid' }).click();
    check(!(await page.getByRole('slider', { name: 'Phason X' }).isVisible()),
      'multigrid hides phason controls');
    await selectPattern(page, 'Penrose Tiling');
    await page.getByRole('combobox', { name: 'Penrose Type' }).click();
    await page.getByRole('option', { name: /P2/ }).click();
    check((await page.getByRole('combobox', { name: 'Penrose Type' }).innerText()).includes('P2'), 'Penrose variant can be selected');
    await page.getByRole('button', { name: 'About this tiling' }).click();
    check(await page.getByRole('dialog').getByText(/P2 uses kites and darts/).isVisible(), 'About describes the selected P2 variant');
    check(await page.getByText('Pattern family: Aperiodic').count() === 1, 'Penrose is not labeled as a vertex configuration');
    await page.keyboard.press('Escape');
    const detail = page.getByRole('slider', { name: 'Detail Level' });
    await detail.focus();
    await page.keyboard.press('ArrowLeft');
    check(Number(await detail.getAttribute('aria-valuenow')) === 3, 'Penrose detail slider works with the keyboard');
    await page.waitForTimeout(500);
    const p2Canvas = await page.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    await page.getByRole('combobox', { name: 'Penrose Type' }).click();
    await page.getByRole('option', { name: /P1/ }).click();
    await page.waitForTimeout(1000);
    await page.getByRole('button', { name: 'About this tiling' }).click();
    check(await page.getByRole('dialog').getByText(/P1 uses pentagons, stars, boats and diamonds/).isVisible(), 'About updates for P1');
    await page.keyboard.press('Escape');
    check((await canvasStats(page)).coloredFraction > 0.5 &&
      p2Canvas !== await page.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL()),
    'Penrose P1 renders when selected');
    await page.getByRole('button', { name: 'Export Image' }).click();
    await page.getByRole('combobox', { name: 'Export Format' }).click();
    await page.getByRole('option', { name: /SVG/ }).click();
    await page.getByRole('combobox', { name: 'Export Size' }).click();
    await page.getByRole('option', { name: /Current Canvas/ }).click();
    const p1Download = page.waitForEvent('download');
    await page.getByRole('button', { name: 'Download' }).click();
    const p1Svg = fs.readFileSync(await (await p1Download).path(), 'utf8');
    const p1Match = await compareSvgToCanvas(page, p1Svg);
    check(p1Match > 0.9, `Current Canvas P1 SVG resembles the view (${Math.round(p1Match * 100)}% sampled pixels)`);
    await page.getByRole('combobox', { name: 'Penrose Type' }).click();
    await page.getByRole('option', { name: /P3/ }).click();
    await page.getByRole('button', { name: 'About this tiling' }).click();
    check(await page.getByRole('dialog').getByText(/P3 uses thick and thin rhombi/).isVisible(), 'About updates for P3');
    await page.keyboard.press('Escape');

    console.log('Install prompt:');
    const showInstallPrompt = () => page.evaluate(() => {
      const event = new Event('beforeinstallprompt', { cancelable: true });
      event.prompt = async () => { window.promptCalledForTest = true; };
      event.userChoice = Promise.resolve({ outcome: 'dismissed', platform: 'web' });
      window.dispatchEvent(event);
    });
    await showInstallPrompt();
    await page.getByRole('button', { name: 'Install', exact: true }).click();
    check(await page.evaluate(() => window.promptCalledForTest === true), 'Install invokes the browser prompt');
    await showInstallPrompt();
    await page.getByRole('button', { name: 'Dismiss install prompt' }).click();
    check(!(await page.getByText('Install Tessella', { exact: true }).isVisible()), 'install prompt close button dismisses it');
    await page.evaluate(() => sessionStorage.removeItem('pwa-prompt-dismissed'));
    await showInstallPrompt();
    await page.getByRole('button', { name: 'Later', exact: true }).click();
    check(!(await page.getByText('Install Tessella', { exact: true }).isVisible()), 'install prompt can be dismissed');

    console.log('Rendering all patterns:');
    for (const name of PATTERNS) {
      await selectPattern(page, name);
      const stats = await canvasStats(page);
      check(
        stats && stats.coloredFraction > 0.5,
        `${name} renders (${Math.round((stats?.coloredFraction ?? 0) * 100)}% coverage)`
      );
      const about = page.getByRole('button', { name: 'About this tiling' });
      await about.press('Enter');
      const dialog = page.getByRole('dialog', { name: `About ${name}` });
      await dialog.waitFor();
      const furtherReading = dialog.getByRole('heading', { name: 'Further reading' }).locator('..');
      check(await dialog.isVisible() && await furtherReading.getByRole('link', { name: /opens in a new tab/ }).isVisible(),
        `${name} has an accessible About panel and further reading`);
      await page.keyboard.press('Escape');
      await dialog.waitFor({ state: 'hidden' });
      if (name === 'Square Tiling') {
        check(await about.evaluate((button) => document.activeElement === button), 'About returns focus on close');
      }
    }

    await page.goto(testUrl('tiling=truncated-square&truncationLevel=0'), { waitUntil: 'networkidle' });
    check(await page.getByText('Vertex configuration: 4.4.4.4').isVisible(), 'zero truncation shows the square-grid vertex configuration');
    await page.getByRole('button', { name: 'About this tiling' }).click();
    check(await page.getByRole('dialog').getByText(/At zero truncation the pattern becomes a square grid/).isVisible(),
      'About explains the zero-truncation case');
    await page.keyboard.press('Escape');

    console.log('Pattern parameter changes re-render:');
    await selectPattern(page, 'Hexagonal Tiling');
    const before = await page.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    const combo = page.getByRole('combobox', { name: 'Hexagon Orientation' });
    await combo.click();
    await page.getByRole('option', { name: /flat/i }).first().click();
    await waitForCanvasChange(page, before);
    check(true, 'hex orientation change updates the canvas');

    console.log('Far panning never blanks the canvas:');
    const canvas = page.locator('canvas[data-active-renderer="true"]');
    const box = await canvas.boundingBox();
    const cx = box.x + box.width / 2;
    const cy = box.y + box.height / 2;
    for (let i = 0; i < 10; i++) {
      await page.mouse.move(cx + 300, cy);
      await page.mouse.down();
      await page.mouse.move(cx - 300, cy + 100, { steps: 8 });
      await page.mouse.up();
      await page.waitForTimeout(80);
    }
    await page.waitForTimeout(800);
    const panStats = await canvasStats(page);
    check(
      panStats.coloredFraction > 0.5,
      `canvas still filled after far pan (${Math.round(panStats.coloredFraction * 100)}%)`
    );

    console.log('Penrose tiles remain stable across buffer regeneration:');
    const stablePan = await browser.newPage({ viewport: { width: 1100, height: 740 } });
    await stablePan.addInitScript(() => localStorage.setItem('tessella.renderer.v1', 'canvas'));
    stablePan.on('pageerror', (e) => pageErrors.push(e.message));
    for (const variant of ['P2', 'P3']) {
      await stablePan.goto(testUrl(`tiling=penrose&penroseType=${variant}&iterations=4&zoom=1`), { waitUntil: 'networkidle' });
      await stablePan.waitForTimeout(500);
      const target = stablePan.locator('canvas[data-active-renderer="true"]');
      const bounds = await target.boundingBox();
      const delta = Math.floor(bounds.width * 0.8);
      const previous = await target.evaluate((element) => element.toDataURL());
      const startX = bounds.x + bounds.width - 10;
      const startY = bounds.y + bounds.height / 2;
      await stablePan.mouse.move(startX, startY);
      await stablePan.mouse.down();
      await stablePan.mouse.move(startX - delta, startY, { steps: 8 });
      await stablePan.mouse.up();
      await stablePan.waitForTimeout(500);
      const match = await target.evaluate(async (element, { previous, delta }) => {
        const image = new Image();
        image.src = previous;
        await image.decode();
        const reference = document.createElement('canvas');
        reference.width = image.width;
        reference.height = image.height;
        const context = reference.getContext('2d');
        context.drawImage(image, 0, 0);
        const before = context.getImageData(0, 0, image.width, image.height).data;
        const after = element.getContext('2d').getImageData(0, 0, element.width, element.height).data;
        const shift = Math.round(delta * element.width / element.getBoundingClientRect().width);
        let matches = 0, total = 0;
        for (let y = 10; y < image.height - 10; y += 17) {
          for (let x = shift + 10; x < image.width - 10; x += 17) {
            const oldIndex = (y * image.width + x) * 4;
            const newIndex = (y * image.width + x - shift) * 4;
            if ([0, 1, 2].every((i) => Math.abs(before[oldIndex + i] - after[newIndex + i]) <= 8)) matches++;
            total++;
          }
        }
        return total ? matches / total : 0;
      }, { previous, delta });
      check(match > 0.97, `${variant} retains the overlapping view after a large pan (${Math.round(match * 100)}% sampled pixels)`);
    }
    await stablePan.close();

    console.log('Deep zoom-out still fills the viewport:');
    const zoomSlider = page.getByRole('slider').nth(0);
    await zoomSlider.focus();
    for (let i = 0; i < 40; i++) await page.keyboard.press('ArrowLeft');
    await page.waitForTimeout(1500);
    const zoomStats = await canvasStats(page);
    check(
      zoomStats.coloredFraction > 0.5,
      `viewport filled at minimum zoom (${Math.round(zoomStats.coloredFraction * 100)}%)`
    );
    await page.goto(testUrl('zoom=4'), { waitUntil: 'networkidle' });
    const highZoom = page.getByRole('slider', { name: 'Zoom Level' });
    check(await highZoom.getAttribute('aria-valuemax') === '5', 'sidebar zoom supports the canvas zoom range');
    await page.locator('aside').getByRole('button', { name: 'Zoom in', exact: true }).click();
    check(Number(await highZoom.getAttribute('aria-valuenow')) > 4, 'zooming in above 300% does not zoom out');

    console.log('Creative palettes and animation:');
    const creative = await browser.newPage({
      viewport: { width: 1100, height: 740 },
      permissions: ['clipboard-read', 'clipboard-write'],
      reducedMotion: 'reduce',
    });
    await creative.addInitScript(() => localStorage.setItem('tessella.renderer.v1', 'canvas'));
    creative.on('pageerror', (e) => pageErrors.push(e.message));
    await creative.goto(testUrl('tiling=penrose&penroseType=P3&iterations=4'), { waitUntil: 'networkidle' });
    await creative.getByRole('combobox', { name: 'Color Scheme' }).click();
    await creative.getByRole('option', { name: 'Custom Palette' }).click();
    await creative.getByLabel('Color 1', { exact: true }).fill('#123456');
    await creative.getByRole('button', { name: 'Add color' }).click();
    check(await creative.getByLabel('Color 5', { exact: true }).isVisible(), 'custom palette colors can be added');
    await creative.getByRole('button', { name: 'Move color 5 up' }).click();
    check(await creative.getByLabel('Color 4', { exact: true }).inputValue() === '#ffffff', 'palette colors can be reordered');
    await creative.getByRole('button', { name: 'Remove color 4' }).click();
    check(await creative.getByLabel('Color 5', { exact: true }).count() === 0, 'palette colors can be removed');
    await creative.getByRole('combobox', { name: 'Palette style' }).click();
    await creative.getByRole('option', { name: 'Smooth gradient' }).click();
    await creative.getByRole('combobox', { name: 'Color mapping' }).click();
    await creative.getByRole('option', { name: 'Spatial gradient' }).click();
    await creative.getByRole('slider', { name: 'Gradient angle' }).waitFor({ state: 'visible' });
    check(await creative.getByRole('slider', { name: 'Gradient angle' }).isVisible() &&
      await creative.getByRole('slider', { name: 'Gradient repeat' }).isVisible(), 'spatial gradients expose angle and repeat controls');
    await creative.getByRole('button', { name: 'Animation', exact: true }).click();
    await creative.waitForTimeout(500);
    const beforeRotation = await creative.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    await creative.getByRole('checkbox', { name: 'Rotate pattern' }).check();
    await creative.waitForTimeout(500);
    const rotationMatch = await creative.evaluate(async (previous) => {
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      const image = new Image();
      image.src = previous;
      await image.decode();
      const reference = document.createElement('canvas');
      reference.width = canvas.width;
      reference.height = canvas.height;
      const context = reference.getContext('2d');
      context.drawImage(image, 0, 0);
      const before = context.getImageData(0, 0, canvas.width, canvas.height).data;
      const after = canvas.getContext('2d').getImageData(0, 0, canvas.width, canvas.height).data;
      let total = 0, matches = 0;
      for (let i = 0; i < before.length; i += 4 * 23) {
        if ([0, 1, 2].every((offset) => Math.abs(before[i + offset] - after[i + offset]) <= 8)) matches++;
        total++;
      }
      return matches / total;
    }, beforeRotation);
    check(rotationMatch > 0.99, `enabling paused rotation preserves the Penrose P3 view (${Math.round(rotationMatch * 100)}% sampled pixels)`);
    await creative.getByRole('combobox', { name: 'Color animation' }).click();
    await creative.getByRole('option', { name: 'Fiber-optic' }).click();
    const rotationSpeed = creative.getByRole('slider', { name: 'Rotation speed' });
    const colorSpeed = creative.getByRole('slider', { name: 'Color speed' });
    await rotationSpeed.focus();
    await rotationSpeed.press('Home');
    await colorSpeed.focus();
    await colorSpeed.press('End');
    check((await rotationSpeed.getAttribute('aria-valuetext'))?.startsWith('0.0001 times') &&
      (await colorSpeed.getAttribute('aria-valuetext'))?.startsWith('3 times'),
    'rotation and color speeds can be set independently');
    await creative.getByRole('button', { name: 'Play animation' }).waitFor({ state: 'visible' });
    check(await creative.getByRole('button', { name: 'Play animation' }).isVisible(), 'animation starts paused with reduced motion');
    await creative.waitForTimeout(500);
    const initialAnimationFrame = await creative.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    const addressBeforePlayback = await creative.evaluate(() => location.search);
    await creative.getByRole('button', { name: 'Play animation' }).click();
    await creative.waitForFunction((previous) => document.querySelector('canvas[data-active-renderer="true"]').toDataURL() !== previous, initialAnimationFrame);
    await creative.waitForTimeout(400);
    check(await creative.getByRole('button', { name: 'Pause animation' }).isVisible(), 'explicit playback works with reduced motion');
    check(new URL(creative.url()).searchParams.get('playing') === 'true',
      'animation playback is saved in the address');
    const playingAddress = await creative.evaluate(() => location.search);
    await creative.waitForTimeout(400);
    check(await creative.evaluate(() => location.search) === playingAddress,
      'animation does not update the address every frame');
    await creative.evaluate(() => {
      Object.defineProperty(document, 'hidden', { configurable: true, value: true });
      document.dispatchEvent(new Event('visibilitychange'));
    });
    const hiddenFrame = await creative.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    await creative.waitForTimeout(300);
    check(await creative.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL()) === hiddenFrame, 'animation stops rendering while hidden');
    await creative.evaluate(() => {
      delete document.hidden;
      document.dispatchEvent(new Event('visibilitychange'));
    });
    await creative.waitForFunction((previous) => document.querySelector('canvas[data-active-renderer="true"]').toDataURL() !== previous, hiddenFrame);
    check(await creative.getByRole('button', { name: 'Pause animation' }).isVisible(), 'animation resumes only when it was playing before hiding');
    await creative.getByRole('button', { name: 'Export Image' }).click();
    await creative.getByRole('combobox', { name: 'Export Format' }).click();
    await creative.getByRole('option', { name: /SVG/ }).click();
    const animatedDownload = creative.waitForEvent('download');
    const exportFrame = await creative.evaluate(() => {
      const frame = document.querySelector('canvas[data-active-renderer="true"]').toDataURL();
      Array.from(document.querySelectorAll('button')).find((button) => button.textContent.trim() === 'Download').click();
      return frame;
    });
    const animatedSvg = fs.readFileSync(await (await animatedDownload).path(), 'utf8');
    const animatedMatch = await compareSvgToCanvas(creative, animatedSvg, exportFrame);
    check(animatedMatch > 0.9, `SVG exports the current animation frame (${Math.round(animatedMatch * 100)}% sampled pixels)`);
    await creative.getByRole('dialog', { name: 'Export Pattern' }).waitFor({ state: 'hidden' });
    await creative.getByRole('button', { name: 'Export Image' }).click();
    await creative.getByRole('combobox', { name: 'Export Format' }).click();
    await creative.getByRole('option', { name: /PNG/ }).click();
    const pngDownload = creative.waitForEvent('download');
    const pngFrame = await creative.evaluate(() => {
      const frame = document.querySelector('canvas[data-active-renderer="true"]').toDataURL();
      Array.from(document.querySelectorAll('button')).find((button) => button.textContent.trim() === 'Download').click();
      return frame;
    });
    const animatedPng = fs.readFileSync(await (await pngDownload).path()).toString('base64');
    const pngMatches = await creative.evaluate(async ({ frame, png }) => {
      const pixels = async (src) => {
        const image = new Image();
        image.src = src;
        await image.decode();
        const canvas = document.createElement('canvas');
        canvas.width = image.width;
        canvas.height = image.height;
        const context = canvas.getContext('2d');
        context.drawImage(image, 0, 0);
        return context.getImageData(0, 0, image.width, image.height).data;
      };
      const expected = await pixels(frame);
      const actual = await pixels(`data:image/png;base64,${png}`);
      return expected.length === actual.length && expected.every((value, index) => value === actual[index]);
    }, { frame: pngFrame, png: animatedPng });
    check(pngMatches, 'PNG exports the exact current animation frame');
    await creative.getByRole('dialog', { name: 'Export Pattern' }).waitFor({ state: 'hidden' });
    await creative.evaluate(() => {
      Array.from(document.querySelectorAll('button')).find((button) => button.textContent.trim() === 'Copy Link').click();
    });
    await creative.waitForTimeout(200);
    const creativeLink = await creative.evaluate(() => navigator.clipboard.readText());
    const creativeUrl = new URL(creativeLink);
    const sharedMotion = JSON.parse(creativeUrl.searchParams.get('motion'));
    check(JSON.parse(creativeUrl.searchParams.get('customPalette')).colors[0] === '#123456' &&
      sharedMotion.rotationSpeed === 0.0001 && sharedMotion.colorSpeed === 3 &&
      !('colorPhase' in sharedMotion) && !('rotationPhase' in sharedMotion) &&
      creativeLink === creative.url(),
    'sharing captures speeds but not phases and copies the address');
    await creative.goto(creativeLink, { waitUntil: 'networkidle' });
    await creative.waitForTimeout(300);
    check(new URL(creative.url()).searchParams.get('playing') === 'true',
      'creative link restores playback state');
    await creative.getByRole('button', { name: 'Animation', exact: true }).click();
    check(await creative.getByRole('button', { name: 'Pause animation' }).isVisible(), 'shared animation starts playing');
    await creative.getByRole('button', { name: 'Pause animation' }).click();
    await creative.getByRole('checkbox', { name: 'Link rotation and color timing' }).check();
    const speedSlider = creative.getByRole('slider', { name: 'Animation speed' });
    await speedSlider.focus();
    await speedSlider.press('Home');
    check(await speedSlider.getAttribute('aria-valuetext') === '0.0001 times; 1 rotation in 33h 20m' &&
      await creative.getByText('Speed: 0.0001×').isVisible() &&
      await creative.getByText('1 rotation in 33h 20m').isVisible(), 'animation displays the minimum speed and rotation time');
    await speedSlider.press('ArrowRight');
    check(await speedSlider.getAttribute('aria-valuetext') !== '0.0001 times; 1 rotation in 33h 20m',
      'slow animation speed can be adjusted precisely');
    await speedSlider.press('End');
    check(await speedSlider.getAttribute('aria-valuetext') === '3 times; 1 rotation in 4s' &&
      await creative.getByText('Speed: 3×').isVisible(), 'animation retains its 3× maximum speed');
    await creative.waitForFunction(() => {
      const motion = JSON.parse(new URLSearchParams(location.search).get('motion'));
      return motion.linked && motion.rotationSpeed === 3 && motion.colorSpeed === 3;
    });
    await creative.getByRole('checkbox', { name: 'Link rotation and color timing' }).uncheck();
    check(await creative.getByRole('slider', { name: 'Rotation speed' }).isVisible() &&
      await creative.getByRole('slider', { name: 'Color speed' }).isVisible(),
    'unlinking exposes separate rotation and color controls');
    const rotationPhase = creative.getByRole('slider', { name: 'Rotation phase' });
    const colorPhase = creative.getByRole('slider', { name: 'Color phase' });
    await rotationPhase.focus();
    await rotationPhase.press('Home');
    await rotationPhase.press('ArrowRight');
    await colorPhase.focus();
    await colorPhase.press('End');
    check(await rotationPhase.getAttribute('aria-valuenow') === '0.01' &&
      await colorPhase.getAttribute('aria-valuenow') === '1', 'rotation and color phases can be adjusted independently');
    await creative.close();
    const denseAnimation = await browser.newPage({ viewport: { width: 1100, height: 740 } });
    await denseAnimation.addInitScript(() => localStorage.setItem('tessella.renderer.v1', 'canvas'));
    await denseAnimation.addInitScript(() => {
      const fillRect = CanvasRenderingContext2D.prototype.fillRect;
      CanvasRenderingContext2D.prototype.fillRect = function (...args) {
        if (window.slowAnimationTest) {
          const end = performance.now() + 60;
          while (performance.now() < end) {}
          window.slowAnimationFrames = (window.slowAnimationFrames || 0) + 1;
        }
        return fillRect.apply(this, args);
      };
    });
    await denseAnimation.goto(testUrl('tiling=penrose&penroseType=P3&iterations=7'), { waitUntil: 'networkidle' });
    await denseAnimation.getByRole('button', { name: 'Animation', exact: true }).click();
    await denseAnimation.getByRole('checkbox', { name: 'Rotate pattern' }).check();
    const denseBefore = await denseAnimation.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    await denseAnimation.evaluate(() => { window.slowAnimationTest = true; });
    await denseAnimation.getByRole('button', { name: 'Play animation' }).click();
    await denseAnimation.waitForFunction(() => window.slowAnimationFrames >= 8, null, { timeout: 30000 });
    const denseAfter = await denseAnimation.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    check(denseBefore !== denseAfter &&
      await denseAnimation.getByRole('button', { name: 'Pause animation' }).isVisible() &&
      await denseAnimation.getByText('Animation paused', { exact: true }).count() === 0,
    'dense animation keeps playing through slow frames without a warning');
    await denseAnimation.evaluate(() => { window.slowAnimationTest = false; });
    await denseAnimation.getByRole('button', { name: 'Pause animation' }).click({ timeout: 10000 });
    check(await denseAnimation.getByRole('button', { name: 'Play animation' }).isVisible(),
      'dense animation can still be paused by the user');
    await denseAnimation.close();

    console.log('Mobile and high-DPI layout:');
    const mobile = await browser.newPage({ viewport: { width: 390, height: 844 }, deviceScaleFactor: 2, hasTouch: true });
    await mobile.addInitScript(() => localStorage.setItem('tessella.renderer.v1', 'canvas'));
    mobile.on('pageerror', (e) => pageErrors.push(e.message));
    await mobile.goto(BASE_URL, { waitUntil: 'networkidle' });
    await mobile.waitForTimeout(800);
    check(await canvasFitsContainer(mobile), 'high-DPI canvas backing size matches the initial viewport');
    check(await pageFitsViewport(mobile), 'mobile page does not scroll vertically');
    check(await mobile.evaluate(() => document.documentElement.scrollWidth === document.documentElement.clientWidth),
      'mobile page does not scroll horizontally');
    check(await mobile.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => Math.abs(canvas.getBoundingClientRect().width - innerWidth) < 2),
      'mobile canvas fills the viewport width');
    check(await mobile.locator('header').count() === 1 &&
      await mobile.getByRole('heading', { name: 'Hexagonal Tiling', exact: true }).isVisible() &&
      await mobile.getByRole('button', { name: 'Controls', exact: true }).isVisible(),
    'mobile header retains the tiling identity and separate Controls drawer trigger');
    check(await mobile.locator('.tessella-toolbar').count() === 0,
      'mobile layout has no secondary toolbar row');
    check(await mobile.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.getBoundingClientRect().top <= 110),
      'single responsive header leaves room for the canvas');
    const mobileControls = mobile.getByRole('button', { name: 'Controls', exact: true });
    check(await mobileControls.getAttribute('aria-expanded') === 'false', 'mobile controls start closed');
    const uncoveredCanvas = await mobile.screenshot({ clip: { x: 335, y: 400, width: 30, height: 30 } });
    await mobileControls.click();
    const drawer = mobile.getByRole('dialog', { name: 'Controls' });
    await drawer.waitFor();
    check(await drawer.evaluate((element) => {
      const bounds = element.getBoundingClientRect();
      return bounds.width <= 280 && innerWidth - bounds.right >= 110;
    }), 'mobile drawer leaves more canvas visible');
    check(uncoveredCanvas.equals(await mobile.screenshot({ clip: { x: 335, y: 400, width: 30, height: 30 } })),
      'opening the drawer does not dim the uncovered canvas');
    check(await drawer.evaluate((element) => element.contains(document.activeElement)), 'mobile drawer receives focus');
    await mobile.keyboard.press('Shift+Tab');
    check(await drawer.evaluate((element) => element.contains(document.activeElement)), 'mobile drawer traps keyboard focus');
    check(await drawer.evaluate((element) => {
      element.scrollTop = element.scrollHeight;
      return element.scrollHeight > element.clientHeight && element.scrollTop > 0;
    }), 'mobile drawer scrolls independently');
    await drawer.evaluate((element) => { element.scrollTop = 0; });
    const randomize = drawer.getByRole('button', { name: 'Randomize Pattern & Colors' });
    check(await randomize.isVisible() && (await randomize.innerText()).trim() === 'Randomize' &&
      await randomize.evaluate((button) => button.scrollWidth <= button.clientWidth),
    'narrow sidebar shows a one-line Randomize label with a full accessible name');
    const canvasBeforeColorChange = await mobile.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    await drawer.getByRole('combobox', { name: 'Color Scheme' }).click();
    await mobile.getByRole('option', { name: 'Rainbow' }).click();
    await mobile.waitForFunction((previous) => document.querySelector('canvas[data-active-renderer="true"]').toDataURL() !== previous, canvasBeforeColorChange);
    await drawer.waitFor({ state: 'visible' });
    check(await drawer.isVisible(), 'canvas updates while the narrower drawer remains open');
    await drawer.getByRole('button', { name: /^Pattern:/ }).click();
    await drawer.getByRole('button', { name: /^Triangular Tiling/ }).click();
    check(await drawer.isVisible() && await drawer.getByRole('combobox', { name: 'Triangle Type' }).isVisible(),
      'drawer stays open with options after choosing a pattern');
    await drawer.getByRole('combobox', { name: 'Triangle Type' }).click();
    await mobile.getByRole('option', { name: /Scalene/ }).click();
    await drawer.getByRole('button', { name: 'Export Image' }).click();
    const mobileExport = mobile.getByRole('dialog', { name: 'Export Pattern' });
    await mobileExport.waitFor();
    await mobileExport.getByRole('button', { name: 'Cancel' }).click();
    await mobileExport.waitFor({ state: 'hidden' });
    check(await drawer.isVisible(), 'nested export dialog closes without closing the drawer');
    await mobile.keyboard.press('Escape');
    await drawer.waitFor({ state: 'hidden' });
    await mobileControls.and(mobile.locator(':focus')).waitFor();
    check(await mobileControls.evaluate((button) => document.activeElement === button), 'Escape closes drawer and restores focus');
    check(await mobile.getByRole('heading', { name: 'Triangular Tiling' }).isVisible(),
      'selected pattern persists after closing the drawer');
    await mobileControls.click();
    check((await drawer.getByRole('combobox', { name: 'Triangle Type' }).innerText()).includes('Scalene'),
      'pattern options persist after reopening the drawer');
    await mobile.mouse.click(375, 400);
    await drawer.waitFor({ state: 'hidden' });
    await mobileControls.and(mobile.locator(':focus')).waitFor();
    check(await mobileControls.evaluate((button) => document.activeElement === button), 'backdrop dismisses drawer and restores focus');
    await mobileControls.click();
    await drawer.getByRole('button', { name: 'Close controls' }).click();
    await drawer.waitFor({ state: 'hidden' });
    await mobileControls.and(mobile.locator(':focus')).waitFor();
    check(await mobileControls.evaluate((button) => document.activeElement === button), 'close button dismisses drawer and restores focus');
    await mobile.getByRole('button', { name: 'More actions' }).click();
    const mobileRendererDetails = mobile.getByRole('button', { name: 'Diagnostics' });
    check(await mobileRendererDetails.isVisible(), 'renderer diagnostics are available on mobile');
    await mobileRendererDetails.click();
    const mobileDetailsCard = mobile.getByRole('dialog', { name: 'Renderer diagnostics' });
    await mobileDetailsCard.waitFor();
    check(await mobileDetailsCard.evaluate((card) => {
      const bounds = card.getBoundingClientRect();
      return bounds.left >= 0 && bounds.right <= innerWidth &&
        bounds.top >= 0 && bounds.bottom <= innerHeight;
    }), 'mobile renderer diagnostics fit in the viewport');
    check(await mobileDetailsCard.getByLabel('Renderer', { exact: true }).isVisible(),
      'mobile diagnostics include renderer selection');
    await mobile.waitForTimeout(300);
    await mobileDetailsCard.getByRole('button', { name: 'Close', exact: true }).click();
    check(await mobileRendererDetails.evaluate((button) => document.activeElement === button),
      'mobile diagnostics restore focus');
    await mobile.getByRole('button', { name: 'About this tiling' }).click();
    const mobileAbout = mobile.getByRole('dialog', { name: 'About Triangular Tiling' });
    check(await mobileAbout.isVisible(), 'About is available on mobile with the sidebar hidden');
    check(await mobileAbout.evaluate((dialog) => {
      const bounds = dialog.getBoundingClientRect();
      return bounds.left >= 0 && bounds.right <= innerWidth && bounds.top >= 0 && bounds.bottom <= innerHeight;
    }), 'About fits within the mobile viewport');
    await mobile.waitForTimeout(300);
    await mobile.keyboard.press('Escape');
    check(await canvasFitsContainer(mobile), 'mobile canvas fills its container after closing the drawer');
    check((await canvasStats(mobile)).coloredFraction > 0.5, 'mobile high-DPI canvas is rendered');
    await mobile.getByTitle('Toggle Fullscreen').click();
    await mobile.waitForFunction(() => !!document.fullscreenElement);
    await mobile.waitForFunction(() => {
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      if (!(canvas instanceof HTMLCanvasElement) || !canvas.parentElement) return false;
      const bounds = canvas.getBoundingClientRect();
      const container = canvas.parentElement.getBoundingClientRect();
      return Math.abs(bounds.width - container.width) < 2 &&
        Math.abs(bounds.height - container.height) < 2 &&
        Math.abs(canvas.width - bounds.width * devicePixelRatio) < 2 &&
        Math.abs(canvas.height - bounds.height * devicePixelRatio) < 2;
    });
    check(await canvasFitsContainer(mobile), 'mobile canvas fills fullscreen');
    await mobile.waitForTimeout(3200);
    check(await mobile.locator('[data-fullscreen-controls]').getAttribute('data-fullscreen-controls') === 'hidden',
      'mobile fullscreen controls fade while idle');
    await mobile.touchscreen.tap(30, 100);
    await mobile.waitForTimeout(250);
    check(await mobile.locator('[data-fullscreen-controls]').getAttribute('data-fullscreen-controls') === 'visible',
      'mobile canvas tap reveals fullscreen controls');
    await mobile.touchscreen.tap(30, 100);
    await mobile.waitForTimeout(250);
    check(await mobile.locator('[data-fullscreen-controls]').getAttribute('data-fullscreen-controls') === 'hidden',
      'second mobile canvas tap hides fullscreen controls');
    await mobile.touchscreen.tap(30, 100);
    await mobile.getByTitle('Exit Fullscreen').waitFor({ state: 'visible' });
    await mobile.getByTitle('Exit Fullscreen').click();
    await mobile.waitForFunction(() => !document.fullscreenElement);
    await mobile.getByTitle('Toggle Fullscreen').and(mobile.locator(':focus')).waitFor();
    check(await mobile.getByTitle('Toggle Fullscreen').evaluate((button) => document.activeElement === button),
      'mobile fullscreen restores focus');
    await mobileControls.click();
    await drawer.getByRole('button', { name: 'Export Image' }).click();
    await mobile.getByRole('dialog', { name: 'Export Pattern' }).waitFor();
    await mobile.setViewportSize({ width: 900, height: 500 });
    await drawer.waitFor({ state: 'hidden' });
    await mobile.getByRole('dialog', { name: 'Export Pattern' }).waitFor({ state: 'hidden' });
    await mobile.waitForFunction(() => document.activeElement?.getAttribute('title') === 'Hide Sidebar');
    check(!(await mobile.getByRole('dialog', { name: 'Export Pattern' }).isVisible()) &&
      await mobile.locator('aside').isVisible() &&
      await mobile.getByTitle('Hide Sidebar').evaluate((button) => document.activeElement === button),
    'switching to desktop closes nested dialogs and restores focus');
    check(await mobile.evaluate(() => getComputedStyle(document.body).pointerEvents !== 'none'),
      'switching to desktop releases the modal');
    await mobile.setViewportSize({ width: 430, height: 800 });
    await mobile.waitForTimeout(600);
    check(await mobile.getByRole('button', { name: 'Controls', exact: true }).getAttribute('aria-expanded') === 'false',
      'returning to mobile leaves controls closed');
    check(await canvasFitsContainer(mobile), 'canvas responds to a mobile viewport resize');
    check(await pageFitsViewport(mobile), 'resized mobile page does not scroll vertically');
    check(await mobile.evaluate(() => document.documentElement.scrollWidth === document.documentElement.clientWidth),
      'resized mobile page does not scroll horizontally');
    check((await canvasStats(mobile)).coloredFraction > 0.5, 'resized mobile canvas is rendered');
    const touch = await mobile.context().newCDPSession(mobile);
    await touch.send('Input.dispatchTouchEvent', { type: 'touchStart', touchPoints: [{ x: 120, y: 400 }] });
    await touch.send('Input.dispatchTouchEvent', { type: 'touchMove', touchPoints: [{ x: 170, y: 430 }] });
    await touch.send('Input.dispatchTouchEvent', { type: 'touchEnd', touchPoints: [] });
    await mobile.waitForTimeout(500);
    check(await mobile.evaluate(() => Number(new URLSearchParams(location.search).get('panX')) !== 0),
      'touch drag pans the mobile canvas');
    const zoomBeforePinch = await mobile.evaluate(() => Number(new URLSearchParams(location.search).get('zoom')));
    await touch.send('Input.dispatchTouchEvent', { type: 'touchStart', touchPoints: [{ x: 120, y: 400 }, { x: 220, y: 400 }] });
    await mobile.waitForTimeout(50);
    await touch.send('Input.dispatchTouchEvent', { type: 'touchMove', touchPoints: [{ x: 100, y: 400 }, { x: 240, y: 400 }] });
    await touch.send('Input.dispatchTouchEvent', { type: 'touchEnd', touchPoints: [] });
    await mobile.waitForTimeout(500);
    check(await mobile.evaluate(() => Number(new URLSearchParams(location.search).get('zoom'))) > zoomBeforePinch,
      'pinch gesture zooms the mobile canvas');
    await touch.detach();
    const landscape = await browser.newPage({ viewport: { width: 568, height: 320 }, deviceScaleFactor: 2, reducedMotion: 'reduce' });
    await landscape.addInitScript(() => localStorage.setItem('tessella.renderer.v1', 'canvas'));
    await landscape.goto(BASE_URL, { waitUntil: 'networkidle' });
    check(await pageFitsViewport(landscape) && await canvasFitsContainer(landscape) &&
      await landscape.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.getBoundingClientRect().height > 0) &&
      await landscape.evaluate(() => document.documentElement.scrollWidth === document.documentElement.clientWidth),
    'short landscape layout fits the viewport and keeps the canvas visible');
    await landscape.getByRole('button', { name: 'Controls', exact: true }).click();
    check(await landscape.getByRole('dialog', { name: 'Controls' }).isVisible(), 'drawer opens with reduced motion');
    await landscape.getByRole('dialog', { name: 'Controls' }).getByRole('button', { name: 'Export Image' }).click();
    const landscapeExport = landscape.getByRole('dialog', { name: 'Export Pattern' });
    await landscapeExport.waitFor();
    check(await landscapeExport.evaluate((dialog) => {
      const bounds = dialog.getBoundingClientRect();
      return bounds.top >= 0 && bounds.bottom <= innerHeight && dialog.scrollHeight > dialog.clientHeight;
    }), 'landscape export dialog fits and scrolls within the viewport');
    await landscapeExport.getByRole('button', { name: 'Cancel' }).click();
    await landscapeExport.waitFor({ state: 'hidden' });
    check(await landscape.getByRole('dialog', { name: 'Controls' }).isVisible(), 'landscape export returns to the drawer');
    await landscape.close();
    const largeText = await browser.newPage({ viewport: { width: 320, height: 844 } });
    await largeText.addInitScript(() => localStorage.setItem('tessella.renderer.v1', 'canvas'));
    await largeText.goto(BASE_URL, { waitUntil: 'networkidle' });
    await largeText.addStyleTag({ content: 'html { font-size: 32px; }' });
    check(await largeText.locator('.tessella-header').evaluate((header) =>
      header.scrollWidth <= header.clientWidth && header.scrollHeight <= header.clientHeight
    ), 'responsive header does not clip at increased text size');
    await largeText.getByRole('button', { name: 'Controls', exact: true }).click();
    check(await largeText.getByRole('dialog', { name: 'Controls' }).evaluate((element) =>
      element.scrollWidth <= element.clientWidth && element.scrollHeight > element.clientHeight
    ), 'drawer remains scrollable without horizontal overflow at increased text size');
    for (const name of ['Randomize Pattern & Colors', 'Reset View', 'Export Image', 'Copy Link']) {
      check(await largeText.getByRole('dialog', { name: 'Controls' }).getByRole('button', { name }).evaluate(
        (button) => button.scrollWidth <= button.clientWidth && button.scrollHeight <= button.clientHeight
      ), `${name} fits the narrower drawer at increased text size`);
    }
    await largeText.getByRole('combobox', { name: 'Color Scheme' }).click();
    await largeText.getByRole('option', { name: 'Custom Palette' }).click();
    for (const name of ['Palette style', 'Color mapping', 'Color 1', 'Move color 1 down', 'Remove color 1']) {
      check(await largeText.getByLabel(name, { exact: true }).evaluate((element) => {
        const bounds = element.getBoundingClientRect();
        const drawer = element.closest('[role=dialog]').getBoundingClientRect();
        return bounds.left >= drawer.left && bounds.right <= drawer.right && element.scrollWidth <= element.clientWidth;
      }), `${name} remains accessible in the enlarged mobile palette editor`);
    }
    await largeText.getByRole('button', { name: 'Animation', exact: true }).click();
    const largeTextSpeed = largeText.getByRole('slider', { name: 'Rotation speed' });
    await largeTextSpeed.focus();
    await largeTextSpeed.press('Home');
    check(await largeText.getByText('1 rotation in 33h 20m').isVisible() &&
      await largeText.getByRole('dialog', { name: 'Controls' }).evaluate((element) =>
        element.scrollWidth <= element.clientWidth
      ), 'rotation time fits the enlarged mobile controls');
    await largeText.close();
    await mobile.close();

    const creativeMobile = await browser.newPage({ viewport: { width: 390, height: 844 }, deviceScaleFactor: 2, hasTouch: true });
    await creativeMobile.addInitScript(() => localStorage.setItem('tessella.renderer.v1', 'canvas'));
    const mobileMotion = JSON.stringify({ rotate: true, colors: 'staggered' });
    await creativeMobile.goto(testUrl(`tiling=penrose&penroseType=P3&iterations=4&motion=${encodeURIComponent(mobileMotion)}`),
      { waitUntil: 'networkidle' });
    await creativeMobile.waitForTimeout(600);
    await creativeMobile.getByRole('button', { name: 'Controls', exact: true }).click();
    const creativeMobileDrawer = creativeMobile.getByRole('dialog', { name: 'Controls' });
    await creativeMobileDrawer.getByRole('button', { name: 'Export Image' }).click();
    await creativeMobile.getByRole('combobox', { name: 'Export Format' }).click();
    await creativeMobile.getByRole('option', { name: /SVG/ }).click();
    const mobileCreativeDownload = creativeMobile.waitForEvent('download');
    await creativeMobile.getByRole('button', { name: 'Download' }).click();
    const mobileCreativeSvg = fs.readFileSync(await (await mobileCreativeDownload).path(), 'utf8');
    const mobileCreativeMatch = await compareSvgToCanvas(creativeMobile, mobileCreativeSvg);
    check(mobileCreativeMatch > 0.9, `high-DPI mobile SVG matches the animation frame (${Math.round(mobileCreativeMatch * 100)}% sampled pixels)`);
    await creativeMobile.getByRole('dialog', { name: 'Export Pattern' }).waitFor({ state: 'hidden' });
    await creativeMobileDrawer.getByRole('button', { name: 'Animation', exact: true }).click();
    const mobileFrameBeforePlay = await creativeMobile.locator('canvas[data-active-renderer="true"]').evaluate((canvas) => canvas.toDataURL());
    await creativeMobileDrawer.getByRole('button', { name: 'Play animation' }).click();
    await creativeMobile.waitForFunction((previous) => document.querySelector('canvas[data-active-renderer="true"]').toDataURL() !== previous, mobileFrameBeforePlay);
    check(await creativeMobileDrawer.getByRole('button', { name: 'Pause animation' }).isVisible(),
      'animation plays on a high-DPI phone-sized canvas');
    await creativeMobile.close();

    const highDpi = await browser.newPage({ viewport: { width: 1400, height: 900 }, deviceScaleFactor: 2 });
    await highDpi.addInitScript(() => localStorage.setItem('tessella.renderer.v1', 'canvas'));
    highDpi.on('pageerror', (e) => pageErrors.push(e.message));
    await highDpi.goto(BASE_URL, { waitUntil: 'networkidle' });
    await highDpi.waitForTimeout(800);
    const highDpiCanvas = highDpi.locator('canvas[data-active-renderer="true"]');
    const beforeHighDpiPan = await highDpiCanvas.screenshot();
    await highDpi.evaluate(() => {
      const time = performance.now() + 1000;
      Object.defineProperty(performance, 'now', { configurable: true, value: () => time });
    });
    try {
      await highDpi.getByTitle('Zoom In').click();
      await highDpi.waitForTimeout(100);
      await highDpi.getByTitle('Zoom In').click();
      await highDpi.waitForTimeout(100);
    } finally {
      await highDpi.evaluate(() => { delete performance.now; });
    }
    await highDpi.getByRole('button', { name: 'Export Image' }).click();
    await highDpi.getByRole('combobox', { name: 'Export Format' }).click();
    await highDpi.getByRole('option', { name: /SVG/ }).click();
    const rapidZoomDownload = highDpi.waitForEvent('download');
    await highDpi.getByRole('button', { name: 'Download' }).click();
    const rapidZoomSvg = fs.readFileSync(await (await rapidZoomDownload).path(), 'utf8');
    const rapidZoomMatch = await compareSvgToCanvas(highDpi, rapidZoomSvg);
    check(rapidZoomMatch > 0.9, `canvas reflects the final rapid zoom (${Math.round(rapidZoomMatch * 100)}% sampled pixels)`);
    const highDpiBox = await highDpiCanvas.boundingBox();
    await highDpi.mouse.move(highDpiBox.x + highDpiBox.width / 2, highDpiBox.y + highDpiBox.height / 2);
    await highDpi.mouse.down();
    await highDpi.mouse.move(highDpiBox.x + highDpiBox.width / 2 + 100, highDpiBox.y + highDpiBox.height / 2 + 50, { steps: 8 });
    await highDpi.mouse.up();
    await highDpi.waitForTimeout(600);
    check(!beforeHighDpiPan.equals(await highDpiCanvas.screenshot()) &&
      (await canvasStats(highDpi)).coloredFraction > 0.5,
    'high-DPI canvas stays rendered after zoom and pan');
    await highDpi.getByRole('button', { name: 'Export Image' }).click();
    await highDpi.getByRole('combobox', { name: 'Export Format' }).click();
    await highDpi.getByRole('option', { name: /PNG/ }).click();
    const highDpiDownload = highDpi.waitForEvent('download');
    await highDpi.getByRole('button', { name: 'Download' }).click();
    const imageBase64 = fs.readFileSync(await (await highDpiDownload).path()).toString('base64');
    const matchingFraction = await highDpi.evaluate(async (data) => {
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      const image = new Image();
      image.src = `data:image/png;base64,${data}`;
      await image.decode();
      if (image.width !== canvas.width || image.height !== canvas.height) return 0;
      const scratch = document.createElement('canvas');
      scratch.width = image.width;
      scratch.height = image.height;
      const ctx = scratch.getContext('2d');
      ctx.drawImage(image, 0, 0);
      const visible = canvas.getContext('2d').getImageData(0, 0, canvas.width, canvas.height).data;
      const exported = ctx.getImageData(0, 0, image.width, image.height).data;
      let total = 0, matches = 0;
      for (let y = 10; y < image.height; y += 37) {
        for (let x = 10; x < image.width; x += 37) {
          const i = (y * image.width + x) * 4;
          if (visible[i] === exported[i] && visible[i + 1] === exported[i + 1] &&
            visible[i + 2] === exported[i + 2] && visible[i + 3] === exported[i + 3]) matches++;
          total++;
        }
      }
      return matches / total;
    }, imageBase64);
    check(matchingFraction === 1, `Current Canvas export matches the high-DPI view (${Math.round(matchingFraction * 100)}% sampled pixels)`);
    await highDpi.getByRole('button', { name: 'Export Image' }).click();
    await highDpi.getByRole('combobox', { name: 'Export Format' }).click();
    await highDpi.getByRole('option', { name: /SVG/ }).click();
    const highDpiSvgDownload = highDpi.waitForEvent('download');
    await highDpi.getByRole('button', { name: 'Download' }).click();
    const highDpiSvg = fs.readFileSync(await (await highDpiSvgDownload).path(), 'utf8');
    const svgMatchingFraction = await compareSvgToCanvas(highDpi, highDpiSvg);
    check(svgMatchingFraction > 0.9, `Current Canvas SVG resembles the high-DPI view (${Math.round(svgMatchingFraction * 100)}% sampled pixels)`);
    await highDpi.close();

    check(pageErrors.length === 0, `no page errors (${pageErrors.length})${pageErrors[0] ? ': ' + pageErrors[0] : ''}`);

  } finally {
    if (browser) await browser.close();
    if (server && server.exitCode === null && server.signalCode === null) {
      server.kill('SIGTERM');
      await new Promise((resolve) => server.once('exit', resolve));
    }
  }

  console.log(failures === 0 ? '\nAll visual checks passed.' : `\n${failures} check(s) FAILED`);
  process.exit(failures === 0 ? 0 : 1);
}

main().catch((e) => {
  console.error(e);
  process.exit(1);
});
