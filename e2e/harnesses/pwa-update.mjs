#!/usr/bin/env node
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createServer } from 'node:http';
import { mkdtemp, cp, readFile, readdir, rm, symlink, writeFile } from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { chromium } from 'playwright';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const fixture = await mkdtemp(path.join(os.tmpdir(), 'tessella-pwa-'));
let browser;
let server;

function build(base) {
  const result = spawnSync(process.execPath, [path.join(root, 'node_modules/vite/bin/vite.js'), 'build'], {
    cwd: fixture,
    env: { ...process.env, BASE_PATH: base },
    encoding: 'utf8',
  });
  if (result.status !== 0) throw new Error(`PWA fixture build failed:\n${result.stdout}\n${result.stderr}`);
}

async function findAssets(directory) {
  const assets = path.join(directory, 'assets');
  const names = await readdir(assets);
  const wasm = names.find((name) => /^tessella-core-.*\.wasm$/.test(name));
  assert.ok(wasm, 'Expected a hashed Wasm asset');
  const shaderCandidates = names.filter((name) => /^hexagonal-.*\.js$/.test(name));
  let shader;
  let metadata;
  for (const name of shaderCandidates) {
    const text = await readFile(path.join(assets, name), 'utf8');
    if (text.includes('fn hex_flat_vertex')) shader = name;
    if (text.includes('"shaderHash"')) metadata = name;
  }
  assert.ok(shader, 'Expected a bundled hexagonal shader');
  assert.ok(metadata, 'Expected bundled matching metadata');
  return { wasm, shader, metadata };
}

try {
  await Promise.all([
    cp(path.join(root, 'app'), path.join(fixture, 'app'), { recursive: true }),
    cp(path.join(root, 'docs'), path.join(fixture, 'docs'), { recursive: true }),
    cp(path.join(root, 'generated'), path.join(fixture, 'generated'), { recursive: true }),
    cp(path.join(root, 'scripts', 'artifact-fingerprint.mjs'),
      path.join(fixture, 'scripts', 'artifact-fingerprint.mjs')),
    cp(path.join(root, 'vite.config.ts'), path.join(fixture, 'vite.config.ts')),
    cp(path.join(root, 'vite-katex-prose.ts'), path.join(fixture, 'vite-katex-prose.ts')),
    cp(path.join(root, 'vite-native-assets.ts'), path.join(fixture, 'vite-native-assets.ts')),
    cp(path.join(root, 'package.json'), path.join(fixture, 'package.json')),
    cp(path.join(root, 'postcss.config.js'), path.join(fixture, 'postcss.config.js')),
    cp(path.join(root, 'tailwind.config.ts'), path.join(fixture, 'tailwind.config.ts')),
    cp(path.join(root, 'tsconfig.json'), path.join(fixture, 'tsconfig.json')),
    symlink(path.join(root, 'node_modules'), path.join(fixture, 'node_modules'), 'dir'),
  ]);
  const shaderFile = path.join(fixture, 'generated/lean-wgsl/hexagonal.wgsl');
  const metadataFile = path.join(fixture, 'generated/lean-wgsl/hexagonal.json');
  const wasmFile = path.join(fixture, 'generated/lean-native/tessella-core.wasm');
  const shaderA = await readFile(shaderFile);
  const metadataA = await readFile(metadataFile);
  const wasmA = await readFile(wasmFile);
  const shaderB = Buffer.concat([shaderA, Buffer.from('\n// pwa update fixture\n')]);
  let hash = 2166136261;
  for (const byte of shaderB) hash = Math.imul(hash ^ byte, 16777619) >>> 0;
  const metadataB = { ...JSON.parse(metadataA), shaderHash: hash };
  const wasmB = Buffer.concat([wasmA, Buffer.from([0, 5, 4, 116, 101, 115, 116])]);
  assert.ok(WebAssembly.validate(wasmB), 'Changed Wasm fixture must remain valid');
  await rm(shaderFile);
  assert.throws(() => build('/'), /Run npm run build:wgsl/);
  await writeFile(shaderFile, shaderA);
  await rm(wasmFile);
  assert.throws(() => build('/'), /Run npm run build:wasm/);
  await writeFile(wasmFile, wasmA);

  browser = await chromium.launch(process.env.CHROMIUM_PATH
    ? { executablePath: process.env.CHROMIUM_PATH }
    : {});
  for (const base of ['/Tessella/']) {
    await writeFile(shaderFile, shaderA);
    await writeFile(metadataFile, metadataA);
    await writeFile(wasmFile, wasmA);
    build(base);
    const first = path.join(fixture, 'first');
    await cp(path.join(fixture, 'dist/public'), first, { recursive: true, force: true });
    const assetsA = await findAssets(first);
    await writeFile(shaderFile, shaderB);
    await writeFile(metadataFile, JSON.stringify(metadataB));
    await writeFile(wasmFile, wasmB);
    build(base);
    const second = path.join(fixture, 'second');
    await cp(path.join(fixture, 'dist/public'), second, { recursive: true, force: true });
    const assetsB = await findAssets(second);
    assert.notEqual(assetsA.wasm, assetsB.wasm);
    assert.notEqual(assetsA.shader, assetsB.shader);

    let activeDirectory = first;
    server = createServer(async (request, response) => {
      const url = new URL(request.url, 'http://localhost');
      if (url.pathname === `${base}__seed`) {
        response.writeHead(200, { 'Content-Type': 'text/html' })
          .end(`<!doctype html><link rel="icon" href="${base}favicon.ico">`);
        return;
      }
      if (!url.pathname.startsWith(base)) {
        response.writeHead(404).end();
        return;
      }
      const relative = url.pathname.slice(base.length) || 'index.html';
      const resolved = path.resolve(activeDirectory, path.extname(relative) ? relative : 'index.html');
      if (!resolved.startsWith(`${activeDirectory}${path.sep}`)) {
        response.writeHead(403).end();
        return;
      }
      try {
        const content = await readFile(resolved);
        const type = {
          '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css',
          '.wasm': 'application/wasm', '.json': 'application/json', '.png': 'image/png',
          '.svg': 'image/svg+xml', '.ico': 'image/x-icon', '.webp': 'image/webp',
        }[path.extname(resolved)] || 'application/octet-stream';
        response.writeHead(200, { 'Content-Type': type, 'Cache-Control': 'no-cache' }).end(content);
      } catch (error) {
        if (error.code !== 'ENOENT') console.error(error);
        response.writeHead(404).end();
      }
    });
    await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve));
    const origin = `http://127.0.0.1:${server.address().port}`;
    const context = await browser.newContext({ viewport: { width: 800, height: 600 } });
    const errors = [];
    context.on('page', (tab) => {
      tab.on('pageerror', (error) => errors.push(error.message));
      tab.on('console', (message) => {
        if (message.type() === 'error') errors.push(`${message.text()} ${message.location().url}`);
      });
    });
    await context.addInitScript(() => {
      if (location.protocol !== 'http:' && location.protocol !== 'https:') return;
      sessionStorage.setItem('pwa-test-navigations', String(Number(sessionStorage.getItem('pwa-test-navigations') || 0) + 1));
      localStorage.setItem('tessella.renderer.v1', 'canvas');
    });
    const page = await context.newPage();
    await page.goto(`${origin}${base}__seed`);
    await page.evaluate(async () => {
      await caches.open('unrelated-cache');
    });
    await page.goto(`${origin}${base}instruments/tiling-workbench?book=periodic&tiling=square`);
    await page.waitForFunction(() => navigator.serviceWorker.controller);
    await page.getByRole('combobox', { name: 'Pattern: Square Tiling', exact: true }).waitFor();
    assert.equal(Number(await page.evaluate(() => sessionStorage.getItem('pwa-test-navigations'))), 2,
      'Initial installation must not reload the app');
    const cacheNames = await page.evaluate(() => caches.keys());
    assert.ok(cacheNames.includes('unrelated-cache'), 'Unrelated cache must be preserved');
    const precached = await page.evaluate(async () => {
      const keys = await Promise.all((await caches.keys()).map(async (name) =>
        (await (await caches.open(name)).keys()).map((request) => new URL(request.url).pathname)));
      return keys.flat();
    });
    assert.ok(precached.includes(`${base}assets/${assetsA.wasm}`), 'Wasm must be precached');
    assert.ok(precached.includes(`${base}assets/${assetsA.shader}`), 'Shader must be precached');
    assert.ok(precached.includes(`${base}tessella-mark.svg`), 'The app mark must be precached');
    assert.ok(precached.includes(`${base}tessella-mark-dark.svg`), 'The dark app mark must be precached');
    const startupRace = await context.newPage();
    await startupRace.addInitScript(() => {
      const originalFetch = window.fetch;
      window.fetch = async (...args) => {
        const response = await originalFetch(...args);
        const url = new URL(args[0] instanceof Request ? args[0].url : String(args[0]), location.href);
        if (url.pathname.endsWith('/index.html') && sessionStorage.getItem('pwa-test-stale-document') === '1') {
          sessionStorage.removeItem('pwa-test-stale-document');
          const html = (await response.text()).replace('</head>', '<meta name="new-build-fixture"></head>');
          return new Response(html, { status: response.status, headers: response.headers });
        }
        return response;
      };
    });
    await startupRace.goto(`${origin}${base}instruments/tiling-workbench?book=periodic&tiling=square`);
    await startupRace.getByRole('combobox', { name: 'Pattern: Square Tiling', exact: true }).waitFor();
    const startupNavigations = await startupRace.evaluate(() => {
      sessionStorage.setItem('pwa-test-stale-document', '1');
      return Number(sessionStorage.getItem('pwa-test-navigations'));
    });
    await startupRace.goto(`${origin}${base}instruments/tiling-workbench?book=periodic&tiling=square`, { waitUntil: 'domcontentloaded' }).catch((error) => {
      if (!error.message.includes('ERR_ABORTED') && !error.message.includes('interrupted by another navigation')) throw error;
    });
    await startupRace.waitForFunction((previous) =>
      Number(sessionStorage.getItem('pwa-test-navigations')) === previous + 2, startupNavigations);
    await startupRace.getByRole('combobox', { name: 'Pattern: Square Tiling', exact: true }).waitFor();
    await startupRace.close();
    const secondTab = await context.newPage();
    await secondTab.goto(`${origin}${base}instruments/tiling-workbench?book=periodic&tiling=triangular`);
    await secondTab.getByRole('combobox', { name: 'Pattern: Triangular Tiling', exact: true }).waitFor();
    const navA = Number(await page.evaluate(() => sessionStorage.getItem('pwa-test-navigations')));
    const navB = Number(await secondTab.evaluate(() => sessionStorage.getItem('pwa-test-navigations')));
    await context.setOffline(true);
    const offline = await context.newPage();
    await offline.goto(`${origin}${base}instruments/tiling-workbench?book=periodic&tiling=hexagonal&offline=new-link`);
    await offline.getByRole('combobox', { name: 'Pattern: Hexagonal Tiling', exact: true }).waitFor();
    await offline.waitForFunction(() => {
      const canvas = document.querySelector('canvas[data-active-renderer="true"]');
      const context = canvas instanceof HTMLCanvasElement && canvas.getContext('2d');
      if (!context || !canvas.width || !canvas.height) return false;
      const pixels = context.getImageData(0, 0, canvas.width, canvas.height).data;
      const colors = new Set();
      for (let index = 0; index < pixels.length; index += 388) {
        colors.add(`${pixels[index]},${pixels[index + 1]},${pixels[index + 2]}`);
        if (colors.size > 2) return true;
      }
      return false;
    }, undefined, { timeout: 30000 });
    const offlineAssets = await offline.evaluate(async ({ base, wasm, shader }) => {
      const wasmResponse = await fetch(`${base}assets/${wasm}`);
      const module = await WebAssembly.compile(await wasmResponse.arrayBuffer());
      const imported = await import(`${base}assets/${shader}`);
      return { wasm: module instanceof WebAssembly.Module, shader: imported.default.includes('fn hex_flat_vertex') };
    }, { base, ...assetsA });
    assert.deepEqual(offlineAssets, { wasm: true, shader: true });
    const cachedFonts = await offline.evaluate(async () => {
      const names = (await Promise.all((await caches.keys()).map(async key =>
        (await caches.open(key)).keys()))).flat().map(request => request.url);
      return ['instrument-sans', 'newsreader', 'ibm-plex-mono'].every(family =>
        names.some(name => name.includes(family) && name.endsWith('.woff2')));
    });
    assert.equal(cachedFonts, true, 'Selected typefaces are available offline');
    await offline.close();
    await context.setOffline(false);

    activeDirectory = second;
    await page.evaluate(async () => (await navigator.serviceWorker.ready).update());
    await page.getByRole('button', { name: 'Update available — Reload' }).waitFor({ timeout: 30000 });
    assert.equal(Number(await page.evaluate(() => sessionStorage.getItem('pwa-test-navigations'))), navA);
    assert.equal(Number(await secondTab.evaluate(() => sessionStorage.getItem('pwa-test-navigations'))), navB);
    await page.getByRole('button', { name: 'Update available — Reload' }).click();
    await Promise.all([page, secondTab].map((tab) =>
      tab.waitForFunction((previous) => Number(sessionStorage.getItem('pwa-test-navigations')) === previous + 1,
        tab === page ? navA : navB, { timeout: 30000 })));
    await page.getByRole('combobox', { name: 'Pattern: Square Tiling', exact: true }).waitFor();
    await secondTab.getByRole('combobox', { name: 'Pattern: Triangular Tiling', exact: true }).waitFor();
    await page.waitForTimeout(500);
    assert.equal(Number(await page.evaluate(() => sessionStorage.getItem('pwa-test-navigations'))), navA + 1);
    assert.equal(Number(await secondTab.evaluate(() => sessionStorage.getItem('pwa-test-navigations'))), navB + 1);
    await context.setOffline(true);
    const updatedAssets = await page.evaluate(async ({ base, wasm, shader, metadata }) => {
      const bytes = await (await fetch(`${base}assets/${wasm}`)).arrayBuffer();
      const imported = await import(`${base}assets/${shader}`);
      const data = JSON.parse((await import(`${base}assets/${metadata}`)).default);
      let hash = 2166136261;
      for (const byte of new TextEncoder().encode(imported.default)) hash = Math.imul(hash ^ byte, 16777619) >>> 0;
      return {
        length: bytes.byteLength,
        validWasm: WebAssembly.validate(bytes),
        shader: imported.default.includes('// pwa update fixture'),
        matched: hash === data.shaderHash,
      };
    }, { base, ...assetsB });
    assert.deepEqual(updatedAssets, { length: wasmB.length, validWasm: true, shader: true, matched: true });
    const oldAssetsRemain = await page.evaluate(async ({ base, wasm, shader }) =>
      Boolean(await caches.match(`${base}assets/${wasm}`) || await caches.match(`${base}assets/${shader}`)),
    { base, ...assetsA });
    assert.equal(oldAssetsRemain, false, 'Obsolete asset entries should be removed after activation');
    assert.deepEqual(errors, [], 'No console or page errors during offline install or update');
    await context.close();
    await new Promise((resolve, reject) => server.close((error) => error ? reject(error) : resolve()));
    server = undefined;
    console.log(`PWA offline and coordinated update passed for ${base}`);
    await rm(first, { recursive: true });
    await rm(second, { recursive: true });
  }
} finally {
  if (browser) await browser.close();
  if (server) await new Promise((resolve) => server.close(resolve));
  await rm(fixture, { recursive: true, force: true });
}
