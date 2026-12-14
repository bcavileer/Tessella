#!/usr/bin/env node
import { spawn } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { chromium } from 'playwright';

const port = process.env.WORKER_PORT || '8797';
const base = `http://127.0.0.1:${port}`;
const stateDir = fs.mkdtempSync(path.join(os.tmpdir(), 'tessella-worker-test-'));
const worker = spawn(process.execPath, ['node_modules/wrangler/bin/wrangler.js', 'dev', '--local', '--ip', '127.0.0.1', '--port', port, '--persist-to', stateDir], {
  env: { ...process.env, WRANGLER_SEND_METRICS: 'false' },
  stdio: ['ignore', 'pipe', 'pipe'],
});
let output = '';
worker.stdout.on('data', (data) => { output += data; });
worker.stderr.on('data', (data) => { output += data; });
let browser;
let failures = 0;
const check = (condition, label) => {
  console.log(`${condition ? '  ✓' : '  ✗ FAIL'} ${label}`);
  if (!condition) failures++;
};
async function request(path, ip = '192.0.2.1', options = {}) {
  return fetch(`${base}${path}`, { ...options, headers: { 'CF-Connecting-IP': ip } });
}
async function requireOk(response) {
  if (!response.ok) {
    throw new Error(`Request failed (${response.status}): ${await response.text()}`);
  }
}

try {
  let ready = false;
  for (let i = 0; i < 120; i++) {
    if (worker.exitCode !== null) break;
    try {
      if ((await request('/wallpaper?format=svg&width=10&height=10')).ok) {
        ready = true;
        break;
      }
    } catch {
      await new Promise((resolve) => setTimeout(resolve, 500));
    }
  }
  if (!ready) throw new Error(`Worker did not start: ${output}`);
  browser = await chromium.launch();
  const page = await browser.newPage();

  const inspection = await request('/inspect?tiling=square&width=240&height=240&tileSize=40', '192.0.2.8');
  const report = await inspection.json();
  check(inspection.ok && inspection.headers.get('content-type').includes('application/json') &&
    report.schemaVersion === 1 && report.tiling.id === 'square' &&
    report.summary.tileCount > 0 && report.summary.unmatchedInteriorEdgeCount === 0 &&
    report.diagnostics.status === 'no-issues-detected' &&
    report.summary.deterministic.connectedComponents === 1 &&
    report.summary.deterministic.eulerCharacteristic === 1 &&
    report.summary.deterministic.holes === 0 &&
    report.summary.deterministic.tJunctionCount === 0 &&
    report.summary.deterministic.orientedEdgeMismatchCount === 0 &&
    report.coverage.sampled === report.coverage.requestedSamples &&
    Number.isInteger(report.coverage.nearEdgeSampleCount) &&
    report.coverage.gapSampleCount === 0 && report.coverage.overlapSampleCount === 0,
  'inspection endpoint returns structured geometry diagnostics');
  const penroseInspection = await request(
    '/inspect?tiling=penrose&penroseType=P1&iterations=4&width=240&height=240&tileSize=40',
    '192.0.2.9'
  );
  const penroseReport = await penroseInspection.json();
  check(penroseInspection.ok && penroseReport.request.parameters.penroseType === 'P1' &&
    Number(penroseReport.summary.polygonCounts['5']) > 0 &&
    Number(penroseReport.summary.polygonCounts['10']) > 0,
  'inspection endpoint applies pattern-specific parameters');
  const ammannInspection = await request(
    '/inspect?tiling=ammann-beenker&phasonX=2500&phasonY=-1200&width=240&height=240&tileSize=40',
    '192.0.2.12'
  );
  const ammannReport = await ammannInspection.json();
  check(ammannInspection.ok && ammannReport.request.parameters.ammannConstruction === 'cut-and-project' &&
    ammannReport.request.parameters.phasonX === 2500 && ammannReport.request.parameters.phasonY === -1200 &&
    ammannReport.coverage.gapSampleCount === 0 && ammannReport.coverage.overlapSampleCount === 0,
  'inspection endpoint applies exact-window phason settings');
  const leanInspection = await request(
    '/inspect?tiling=rhombitrihexagonal&width=240&height=240&tileSize=40',
    '192.0.2.10'
  );
  const leanReport = await leanInspection.json();
  check(leanInspection.ok &&
    leanReport.diagnostics.backend.id === 'native' &&
    leanReport.summary.vertexConfigurations.some(({ configuration }) => configuration === '3-4-6-4') &&
    leanReport.summary.unmatchedInteriorEdgeCount === 0,
  'inspection endpoint uses the native rhombitrihexagonal generator in the Worker');
  const truncatedTrihexagonalInspection = await request(
    '/inspect?tiling=truncated-trihexagonal&width=240&height=240&tileSize=40',
    '192.0.2.11'
  );
  const truncatedTrihexagonalReport = await truncatedTrihexagonalInspection.json();
  check(truncatedTrihexagonalInspection.ok &&
    truncatedTrihexagonalReport.diagnostics.backend.id === 'native' &&
    truncatedTrihexagonalReport.summary.vertexConfigurations.some(({ configuration }) => configuration === '12-4-6') &&
    truncatedTrihexagonalReport.summary.unmatchedInteriorEdgeCount === 0 &&
    truncatedTrihexagonalReport.coverage.gapSampleCount === 0 &&
    truncatedTrihexagonalReport.coverage.overlapSampleCount === 0,
  'inspection endpoint checks 4.6.12 geometry in the Worker');

  const vector = await request('/wallpaper?format=svg&width=300&height=200&tiling=square&rotation=45&tileSpacing=0.2&showGridLines=false');
  await requireOk(vector);
  const svg = await vector.text();
  const info = await page.evaluate((text) => {
    const doc = new DOMParser().parseFromString(text, 'image/svg+xml');
    return {
      width: doc.documentElement.getAttribute('width'),
      height: doc.documentElement.getAttribute('height'),
      polygons: doc.querySelectorAll('polygon').length,
      images: doc.querySelectorAll('image').length,
      stroke: doc.querySelectorAll('polygon[stroke]').length,
      errors: doc.querySelectorAll('parsererror').length,
    };
  }, svg);
  check(vector.ok && vector.headers.get('content-type') === 'image/svg+xml' &&
    info.width === '300' && info.height === '200' && info.polygons > 0 &&
    info.images === 0 && info.stroke === 0 && info.errors === 0 && svg.includes('rotate(45)'),
  'SVG contains real polygons with requested dimensions and settings');

  const creativeParams = new URLSearchParams({
    format: 'svg', width: '300', height: '200', tiling: 'square', colorScheme: 'custom',
    customPalette: JSON.stringify({ version: 1, colors: ['#ff0000', '#0000ff'], style: 'gradient', mapping: 'spatial', angle: 0, scale: 8 }),
    motion: JSON.stringify({ rotate: true, colors: 'sync', rotationSpeed: 0.0001, colorSpeed: 2 }),
  });
  const creativeResponse = await request(`/wallpaper?${creativeParams}`, '192.0.2.90');
  await requireOk(creativeResponse);
  const creativeSvg = await creativeResponse.text();
  check(creativeSvg.includes('rotate(0)') && /fill="#[0-9a-f]{6}"/i.test(creativeSvg),
    'wallpaper renders a custom palette with phase-free motion settings');
  const creativePngParams = new URLSearchParams(creativeParams);
  creativePngParams.set('format', 'png');
  const creativePng = await request(`/wallpaper?${creativePngParams}`, '192.0.2.92');
  await requireOk(creativePng);
  const creativePngData = Buffer.from(await creativePng.arrayBuffer()).toString('base64');
  const creativeMatch = await page.evaluate(async ({ svgText, pngData }) => {
    const url = URL.createObjectURL(new Blob([svgText], { type: 'image/svg+xml' }));
    try {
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
      const expected = await pixels(url);
      const actual = await pixels(`data:image/png;base64,${pngData}`);
      let total = 0, matches = 0;
      for (let i = 0; i < expected.length; i += 4 * 13) {
        if ([0, 1, 2].every((offset) => Math.abs(expected[i + offset] - actual[i + offset]) < 20)) matches++;
        total++;
      }
      return matches / total;
    } finally {
      URL.revokeObjectURL(url);
    }
  }, { svgText: creativeSvg, pngData: creativePngData });
  check(creativeMatch > 0.9, 'custom palette PNG matches the Worker SVG');
  creativeParams.set('customPalette', JSON.stringify({ version: 1, colors: ['red', '#0000ff'], style: 'gradient', mapping: 'spatial', angle: 0, scale: 8 }));
  const invalidPalette = await request(`/wallpaper?${creativeParams}`, '192.0.2.91');
  const invalidPaletteBody = await invalidPalette.json();
  check(invalidPalette.status === 400 && invalidPaletteBody.error === 'Invalid parameters: customPalette',
    'wallpaper rejects invalid custom palette settings');

  for (const format of ['png', 'jpeg']) {
    const response = await request(`/wallpaper?format=${format}&width=300&height=200&tiling=square&rotation=45&tileSpacing=0.2&showGridLines=false`, '192.0.2.7');
    await requireOk(response);
    const bytes = Buffer.from(await response.arrayBuffer());
    const type = format === 'png' ? 'image/png' : 'image/jpeg';
    const match = await page.evaluate(async ({ svgText, data, type }) => {
      async function pixels(url) {
        const bitmap = new Image();
        bitmap.src = url;
        await bitmap.decode();
        const canvas = document.createElement('canvas');
        canvas.width = bitmap.width;
        canvas.height = bitmap.height;
        const ctx = canvas.getContext('2d');
        ctx.drawImage(bitmap, 0, 0);
        return ctx.getImageData(0, 0, canvas.width, canvas.height).data;
      }
      const svgUrl = URL.createObjectURL(new Blob([svgText], { type: 'image/svg+xml' }));
      try {
        const reference = await pixels(svgUrl);
        const actual = await pixels(`data:${type};base64,${data}`);
        let matches = 0, count = 0;
        for (let i = 0; i < reference.length; i += 4 * 13) {
          if ([0, 1, 2].every((n) => Math.abs(reference[i + n] - actual[i + n]) < 20)) matches++;
          count++;
        }
        return matches / count;
      } finally {
        URL.revokeObjectURL(svgUrl);
      }
    }, { svgText: svg, data: bytes.toString('base64'), type });
    check(response.ok && match > 0.9, `${format.toUpperCase()} matches the configured SVG (${Math.round(match * 100)}% sampled pixels)`);
  }

  for (const format of ['png', 'jpeg']) {
    const response = await request(`/wallpaper?format=${format}&width=3840&height=2160`);
    await requireOk(response);
    const bytes = Buffer.from(await response.arrayBuffer());
    const type = format === 'png' ? 'image/png' : 'image/jpeg';
    const image = await page.evaluate(async ({ data, type }) => {
      const bitmap = await createImageBitmap(await (await fetch(`data:${type};base64,${data}`)).blob());
      const canvas = document.createElement('canvas');
      canvas.width = 100;
      canvas.height = 100;
      const ctx = canvas.getContext('2d');
      ctx.drawImage(bitmap, 0, 0, 100, 100);
      const pixels = ctx.getImageData(0, 0, 100, 100).data;
      const colors = new Set();
      for (let i = 0; i < pixels.length; i += 4) colors.add(`${pixels[i]},${pixels[i + 1]},${pixels[i + 2]}`);
      return { width: bitmap.width, height: bitmap.height, colors: colors.size };
    }, { data: bytes.toString('base64'), type });
    check(response.ok && response.headers.get('content-type') === type &&
      image.width === 3840 && image.height === 2160 && image.colors > 3,
    `${format.toUpperCase()} is a decoded, nonblank 4K wallpaper`);
  }

  for (const [index, tiling] of [
    'square', 'triangular', 'hexagonal', 'truncated-square', 'trihexagonal',
    'elongated-triangular',
    'snub-hexagonal', 'truncated-hexagonal', 'snub-square', 'rhombitrihexagonal',
    'truncated-trihexagonal',
    'penrose', 'ammann-beenker',
  ].entries()) {
    const response = await request(
      `/wallpaper?format=svg&width=320&height=240&tiling=${tiling}`,
      `192.0.2.${30 + index}`
    );
    const text = await response.text();
    check(response.ok && text.includes('<polygon ') && !text.includes('<image '), `${tiling} produces vector tiles`);
  }
  for (const [index, variant] of ['P2', 'P3'].entries()) {
    const url = `/wallpaper?format=svg&width=600&height=400&tiling=penrose&penroseType=${variant}&tileSize=55`;
    const first = await request(url, `192.0.2.${100 + index}`);
    const second = await request(`${url}&panX=-100`, `192.0.2.${100 + index}`);
    const comparison = await page.evaluate(({ a, b }) => {
      const tiles = (svg) => [...new DOMParser().parseFromString(svg, 'image/svg+xml').querySelectorAll('polygon')]
        .map((polygon) => {
          const points = polygon.getAttribute('points').split(' ').map((point) => point.split(',').map(Number));
          if (!points.every(([x, y]) => x > 110 && x < 590 && y > 10 && y < 390)) return null;
          return `${polygon.getAttribute('fill')}:${points.map(([x, y]) =>
            `${Math.round(x * 1e4)},${Math.round(y * 1e4)}`).sort().join(';')}`;
        }).filter(Boolean).sort();
      const firstTiles = tiles(a);
      const secondTiles = tiles(b);
      return { count: firstTiles.length, secondCount: secondTiles.length,
        matches: JSON.stringify(firstTiles) === JSON.stringify(secondTiles) };
    }, { a: await first.text(), b: await second.text() });
    check(first.ok && second.ok && comparison.count > 20 && comparison.matches,
      `${variant} Worker SVG retains overlapping tile geometry and colors when panned (${comparison.count}/${comparison.secondCount} tiles)`);
  }
  const detailed = await request('/wallpaper?tiling=penrose&penroseType=P1&iterations=7&width=3840&height=2160&format=jpeg', '192.0.2.6');
  await requireOk(detailed);
  const detailedBytes = Buffer.from(await detailed.arrayBuffer());
  const detailedSize = await page.evaluate(async (data) => {
    const bitmap = await createImageBitmap(await (await fetch(`data:image/jpeg;base64,${data}`)).blob());
    return [bitmap.width, bitmap.height];
  }, detailedBytes.toString('base64'));
  check(detailed.ok && detailedSize[0] === 3840 && detailedSize[1] === 2160,
    'maximum-detail Penrose P1 produces a 4K JPEG');

  const periodicLimit = await request(
    '/wallpaper?format=svg&width=1&height=3840&tiling=triangular&zoom=0.1&tileSize=10',
    '192.0.2.20',
  );
  const periodicLimitBody = await periodicLimit.json();
  check(periodicLimit.status === 400 &&
    periodicLimitBody.error.includes('periodic request is invalid or exceeds resource limits'),
  'Worker returns HTTP 400 for a periodic Wasm cell-limit refusal');

  for (const [index, [path, status]] of [
    ['/inspect?tiling=unknown', 400],
    ['/inspect?width=999', 400],
    ['/inspect?width=1&width=2', 400],
    ['/inspect?colorScheme=rainbow', 400],
    ['/inspect?width=500&height=500&tileSize=10', 400],
    ['/wallpaper?width=9999', 400],
    ['/wallpaper?width=1&width=2', 400],
    ['/wallpaper?format=gif', 400],
    ['/wallpaper?tileSpacing=bad', 400],
    ['/wallpaper?showGridLines=maybe', 400],
    ['/wallpaper?tiling=unknown', 400],
    ['/wallpaper?zoom=0.1&tileSize=10', 400],
    ['/wallpaper?unexpected=1', 400],
    ['/other', 404],
  ].entries()) {
    check((await request(path, `192.0.2.${10 + index}`)).status === status, `${path} returns ${status}`);
  }
  check((await request('/wallpaper', '192.0.2.3', { method: 'POST' })).status === 405, 'unsupported method returns 405');
  check((await request('/inspect', '192.0.2.3', { method: 'POST' })).status === 405, 'inspection rejects unsupported methods');
  let limited;
  for (let i = 0; i < 11; i++) {
    limited = await request('/wallpaper?width=10&height=10', '192.0.2.4');
  }
  check(limited.status === 429, 'rate limit rejects excessive requests');
  if (failures) process.exitCode = 1;
} finally {
  if (browser) await browser.close();
  if (worker.exitCode === null && worker.signalCode === null) {
    worker.kill('SIGTERM');
    await new Promise((resolve) => worker.once('exit', resolve));
  }
  fs.rmSync(stateDir, { recursive: true, force: true });
  if (failures) console.error(output);
}
