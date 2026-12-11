import { existsSync } from 'node:fs';
import path from 'node:path';
import { describe, expect, it } from 'vitest';
import { initializeNativeCore, setNativeCoreLoader } from '@/lib/lean-native';
import { useNativeNodeHost } from '@/lib/lean-native-node';
import { Point, Tile } from '@/types/tiling';
import { bbox, boundsIntersect } from '../geometry';
import {
  decodeGeneratorBuffer,
  AmmannBeenkerGeneratorRequest,
  GeneratorBackend,
  GeneratorRequest,
  generateWithBackend,
  PeriodicGeneratorRequest,
} from '../generator-boundary';
import {
  nativeGeneratorBackend,
  typescriptGeneratorBackend,
} from '../generator-backends';
import { planPenroseSubdivision } from '../penrose';
import { checkCoverage, checkEdgeToEdge } from './helpers';

const REQUESTS: GeneratorRequest[] = [
  {
    tiling: 'penrose-p2',
    bounds: { minX: -120, minY: -90, maxX: 120, maxY: 90 },
    tileSize: 40,
    detail: 2,
  },
  // Depth 9 with rotation.
  {
    tiling: 'penrose-p2',
    bounds: { minX: -800, minY: -600, maxX: 800, maxY: 600 },
    tileSize: 40,
    detail: 4,
  },
  {
    tiling: 'penrose-p3',
    bounds: { minX: -120, minY: -90, maxX: 120, maxY: 90 },
    tileSize: 40,
    detail: 2,
  },
  {
    tiling: 'penrose-p3',
    bounds: { minX: -800, minY: -600, maxX: 800, maxY: 600 },
    tileSize: 40,
    detail: 4,
  },
  {
    tiling: 'rhombitrihexagonal',
    bounds: { minX: -160, minY: -120, maxX: 160, maxY: 120 },
    tileSize: 30,
  },
];

const periodicBounds = { minX: -93.25, minY: -67.25, maxX: 104.25, maxY: 72.25 };
const periodicRequests: PeriodicGeneratorRequest[] = [
  { tiling: 'square', bounds: periodicBounds, tileSize: 30 },
  ...(['equilateral', 'isosceles', 'scalene'] as const).map((triangleType) => ({
    tiling: 'triangular' as const, bounds: periodicBounds, tileSize: 30,
    params: { triangleType },
  })),
  ...(['pointy', 'flat'] as const).map((hexOrientation) => ({
    tiling: 'hexagonal' as const, bounds: periodicBounds, tileSize: 30,
    params: { hexOrientation },
  })),
  ...[0, 1e-11, 1e-10, 0.25, 1].map((truncationLevel) => ({
    tiling: 'truncated-square' as const, bounds: periodicBounds, tileSize: 30,
    params: { truncationLevel },
  })),
  { tiling: 'trihexagonal', bounds: periodicBounds, tileSize: 30 },
  { tiling: 'elongated-triangular', bounds: periodicBounds, tileSize: 30 },
  ...(['right', 'left'] as const).map((snubChirality) => ({
    tiling: 'snub-hexagonal' as const, bounds: periodicBounds, tileSize: 30,
    params: { snubChirality },
  })),
  { tiling: 'truncated-hexagonal', bounds: periodicBounds, tileSize: 30 },
  ...(['right', 'left'] as const).map((snubChirality) => ({
    tiling: 'snub-square' as const, bounds: periodicBounds, tileSize: 30,
    params: { snubChirality },
  })),
  { tiling: 'rhombitrihexagonal', bounds: periodicBounds, tileSize: 30 },
];
REQUESTS.push(...periodicRequests);

function vertexDistance(left: Point, right: Point): number {
  return Math.hypot(left.x - right.x, left.y - right.y);
}

function orientedError(left: Tile, right: Tile): number {
  if (left.vertices.length !== right.vertices.length) return Infinity;
  let minimum = Infinity;
  for (let reverse = 0; reverse < 2; reverse++) {
    const ordered = reverse === 0
      ? right.vertices
      : [...right.vertices].reverse();
    for (let start = 0; start < ordered.length; start++) {
      let maximum = 0;
      for (let index = 0; index < ordered.length; index++) {
        maximum = Math.max(
          maximum,
          vertexDistance(left.vertices[index], ordered[(start + index) % ordered.length]),
        );
      }
      minimum = Math.min(minimum, maximum);
    }
  }
  return minimum;
}

function compareMultiset(
  actual: Tile[],
  expected: Tile[],
  tolerance: number,
): number {
  expect(actual).toHaveLength(expected.length);
  const unmatched = [...expected];
  let maximum = 0;
  for (const tile of actual) {
    let bestIndex = -1;
    let bestError = Infinity;
    for (let index = 0; index < unmatched.length; index++) {
      if (tile.colorIndex !== unmatched[index].colorIndex) continue;
      const error = orientedError(tile, unmatched[index]);
      if (error < bestError) {
        bestError = error;
        bestIndex = index;
      }
    }
    maximum = Math.max(maximum, bestError);
    expect(bestError, `${tile.colorIndex}: ${tile.vertices.length}`).toBeLessThanOrEqual(tolerance);
    if (bestIndex >= 0) unmatched.splice(bestIndex, 1);
  }
  expect(unmatched).toHaveLength(0);
  return maximum;
}

// The WebAssembly core comes from `npm run build:wasm`. Without it the native
// backend is skipped, unless a build is required (CI sets this).
const nativeBuilt = existsSync(
  path.join(process.cwd(), 'generated', 'lean-native', 'tessella-core.wasm'),
);
if (!nativeBuilt && process.env.TESSELLA_REQUIRE_NATIVE === '1') {
  throw new Error('generated/lean-native/tessella-core.wasm is missing; run npm run build:wasm.');
}

function backendsFor() {
  return [
    typescriptGeneratorBackend,
    ...(nativeBuilt ? [nativeGeneratorBackend] : []),
  ];
}

useNativeNodeHost();

describe.each(REQUESTS)('$tiling $params backend conformance', (request) => {
  it.each(backendsFor())('$label counts, kinds, multiset, edges and coverage', async (backend) => {
    const reference = await typescriptGeneratorBackend.generate(request);
    const expected = decodeGeneratorBuffer(reference, request);
    const result = await backend.generate(request);
    const actual = decodeGeneratorBuffer(result, request);
    const isPenrose = request.tiling === 'penrose-p2' || request.tiling === 'penrose-p3';
    const penroseVariant = request.tiling === 'penrose-p2' ? 'P2' : 'P3';
    // Penrose coordinates scale with the wheel radius, so allow a relative error.
    const patchRadius = isPenrose
      ? planPenroseSubdivision(
        request.bounds,
        request.tileSize,
        { penroseType: penroseVariant, iterations: request.detail },
        penroseVariant,
      ).radius
      : 1;
    const tolerance = 1e-9 * Math.max(1, patchRadius);

    expect(actual.map((tile) => tile.vertices.length).sort())
      .toEqual(expected.map((tile) => tile.vertices.length).sort());
    expect(actual.map((tile) => tile.colorIndex).sort())
      .toEqual(expected.map((tile) => tile.colorIndex).sort());
    compareMultiset(actual, expected, tolerance);

    const core = {
      minX: request.bounds.minX * 0.5,
      minY: request.bounds.minY * 0.5,
      maxX: request.bounds.maxX * 0.5,
      maxY: request.bounds.maxY * 0.5,
    };
    const cut = request.tiling === 'truncated-square'
      ? (request.params?.truncationLevel ?? 1) * (2 * request.tileSize / (2 + Math.SQRT2))
      : 0;
    const edgeEpsilon = isPenrose ? 1e-4 : cut >= 1e-9 ? Math.min(1e-8, cut / 100) : 1e-8;
    expect(checkEdgeToEdge(actual, core, edgeEpsilon).mismatched).toEqual([]);
    const coverage = checkCoverage(actual, core, 256, isPenrose ? 1e-3 : 1e-8);
    expect(coverage.gaps).toEqual([]);
    expect(coverage.overlaps).toEqual([]);
    expect(actual.every((tile) => boundsIntersect(bbox(tile.vertices), request.bounds))).toBe(true);
  });
});

it.skipIf(!nativeBuilt).each(periodicRequests)(
  '$tiling $params matches after viewport translation',
  async (request) => {
    for (const bounds of [
      { minX: 28.125, minY: -184.125, maxX: 130.125, maxY: -67.125 },
      { minX: -100063.125, minY: 100019.125, maxX: -99943.125, maxY: 100107.125 },
      { minX: 0, minY: 0, maxX: 120, maxY: 90 },
    ]) {
      const translated = { ...request, bounds };
      const expected = decodeGeneratorBuffer(await typescriptGeneratorBackend.generate(translated), translated);
      const actual = decodeGeneratorBuffer(await nativeGeneratorBackend.generate(translated), translated);
      // Floating-point formulas can disagree only on a tile exactly touching the
      // outer boundary. Still compare all tiles that meet the viewport interior.
      const inset = 1e-6;
      const meetsInterior = (tile: Tile) => {
        const box = bbox(tile.vertices);
        return box.maxX > bounds.minX + inset && box.minX < bounds.maxX - inset &&
          box.maxY > bounds.minY + inset && box.minY < bounds.maxY - inset;
      };
      compareMultiset(actual.filter(meetsInterior), expected.filter(meetsInterior), 1e-8);
      if (request.tiling === 'square') compareMultiset(actual, expected, 1e-8);
    }
  },
);

it.skipIf(!nativeBuilt)('matches Ammann-Beenker tiles, edges and coverage across translated viewports', async () => {
  for (const bounds of [
    { minX: -120, minY: -90, maxX: 120, maxY: 90 },
    { minX: 28.125, minY: -184.125, maxX: 130.125, maxY: -67.125 },
    { minX: -100063.125, minY: 100019.125, maxX: -99943.125, maxY: 100107.125 },
  ]) {
    const request: AmmannBeenkerGeneratorRequest = { tiling: 'ammann-beenker', bounds, tileSize: 30 };
    const expected = decodeGeneratorBuffer(await typescriptGeneratorBackend.generate(request), request);
    const actual = decodeGeneratorBuffer(await nativeGeneratorBackend.generate(request), request);
    compareMultiset(actual, expected, 1e-8);
    const core = {
      minX: bounds.minX + (bounds.maxX - bounds.minX) * 0.25,
      minY: bounds.minY + (bounds.maxY - bounds.minY) * 0.25,
      maxX: bounds.maxX - (bounds.maxX - bounds.minX) * 0.25,
      maxY: bounds.maxY - (bounds.maxY - bounds.minY) * 0.25,
    };
    expect(checkEdgeToEdge(actual, core, 1e-7).mismatched).toEqual([]);
    const coverage = checkCoverage(actual, core, 128, 1e-7);
    expect(coverage.gaps).toEqual([]);
    expect(coverage.overlaps).toEqual([]);
  }
});

it.skipIf(!nativeBuilt)('uses the separate Ammann-Beenker detail bounds across sizing transitions', async () => {
  for (const halfSpan of [1500, 1700, 2100]) {
    const request: AmmannBeenkerGeneratorRequest = {
      tiling: 'ammann-beenker',
      bounds: { minX: -100, minY: -80, maxX: 100, maxY: 80 },
      detailBounds: { minX: -halfSpan, minY: -halfSpan, maxX: halfSpan, maxY: halfSpan },
      tileSize: 10,
    };
    const expected = decodeGeneratorBuffer(await typescriptGeneratorBackend.generate(request), request);
    const actual = decodeGeneratorBuffer(await nativeGeneratorBackend.generate(request), request);
    compareMultiset(actual, expected, 1e-8);
  }
});

it.skipIf(!nativeBuilt)('accepts a full adaptive-detail Ammann-Beenker viewport', async () => {
  const core = await initializeNativeCore();
  const result = core.ammannBeenker(-5000, -5000, 5000, 5000, 5000 / 160);
  expect(result.length).toBeGreaterThan(100_000);
  expect(core.memoryBytes()).toBeLessThan(128 * 1024 * 1024);
});

it.skipIf(!nativeBuilt)('matches every truncated-square slider step', async () => {
  const core = { minX: -45, minY: -30, maxX: 45, maxY: 30 };
  for (let step = 0; step <= 20; step++) {
    const request: PeriodicGeneratorRequest = {
      tiling: 'truncated-square', bounds: periodicBounds, tileSize: 30,
      params: { truncationLevel: step / 20 },
    };
    const expected = decodeGeneratorBuffer(await typescriptGeneratorBackend.generate(request), request);
    const actual = decodeGeneratorBuffer(await nativeGeneratorBackend.generate(request), request);
    compareMultiset(actual, expected, 1e-8);
    expect(checkEdgeToEdge(actual, core, 1e-8).mismatched).toEqual([]);
    const coverage = checkCoverage(actual, core, 128, 1e-8);
    expect(coverage.gaps).toEqual([]);
    expect(coverage.overlaps).toEqual([]);
  }
});

it.each(['unavailable', 'throws'] as const)(
  'falls back to TypeScript when a preferred backend is %s',
  async (mode) => {
  const request = REQUESTS[0];
  const failingBackend: GeneratorBackend = {
    id: 'native',
    label: `${mode} native`,
    available: () => mode === 'throws',
    generate: () => { throw new Error('load failed'); },
  };
  const result = await generateWithBackend(
    request,
    failingBackend,
    typescriptGeneratorBackend,
  );
  expect(result.backend.id).toBe('typescript');
  expect(result.backend.fallbackReason).toMatch(/unavailable|load failed/);
  expect(result.tiles.length).toBeGreaterThan(0);
  },
);

it('reports the native backend unavailable when its module cannot be loaded', async () => {
  setNativeCoreLoader(() => Promise.reject(new Error('no module')));
  try {
    expect(await nativeGeneratorBackend.available()).toBe(false);
    await expect(nativeGeneratorBackend.generate(REQUESTS[0])).rejects.toThrow(/no module/);
    const result = await generateWithBackend(
      REQUESTS[0],
      nativeGeneratorBackend,
      typescriptGeneratorBackend,
    );
    expect(result.backend.id).toBe('typescript');
    expect(result.backend.fallbackReason).toMatch(/unavailable/);
  } finally {
    useNativeNodeHost();
  }
});

it('rejects tile kinds and vertex counts that do not belong to the requested tiling', () => {
  const square: PeriodicGeneratorRequest = { tiling: 'square', bounds: periodicBounds, tileSize: 30 };
  expect(() => decodeGeneratorBuffer([1, 4, 0, 0, 1, 0, 1, 1, 0, 1], square))
    .toThrow(/malformed/);
  expect(() => decodeGeneratorBuffer([0, 8, ...Array(16).fill(0)], REQUESTS[0]))
    .toThrow(/malformed/);
});

// Linear memory never shrinks, so a leak shows up as growth across repeated
// calls. (Lean 4.36's stdlib leaked one object per Float.ofNat/Float.ofInt on
// 32-bit targets; WebAssembly grew by several megabytes per call.)
it.skipIf(!nativeBuilt)('keeps the native core\'s memory flat across repeated calls', async () => {
  const core = await initializeNativeCore();
  const calls = [
    () => core.rhombitrihexagonal(-960, -540, 960, 540, 30),
    ...Array.from({ length: 10 }, (_, tiling) =>
      () => core.periodic(tiling, 0, 1, -320, -240, 320, 240, 30)),
    () => core.ammannBeenker(-320, -240, 320, 240, 30),
    () => core.penroseP2(1000, 0, 7, -0.3, -0.3, 0.3, 0.3),
    () => core.penroseP3(1000, 0, 7, -0.3, -0.3, 0.3, 0.3),
  ];
  for (const call of calls) {
    for (let i = 0; i < 5; i++) call(); // warm up: first calls size the heap
    const settled = core.memoryBytes();
    for (let i = 0; i < 40; i++) call();
    expect(core.memoryBytes() - settled).toBeLessThanOrEqual(1 << 20);
  }
});

it.skipIf(!nativeBuilt)('refuses invalid, excessive and near-degenerate Ammann-Beenker requests', async () => {
  const core = await initializeNativeCore();
  for (const args of [
    [NaN, -1, 1, 1, 30],
    [1, 1, -1, -1, 30],
    [-1, -1, 1, 1, 0],
    [1e30, 0, 1e30, 1, 30],
    [-1e6, -1e6, 1e6, 1e6, 1],
    [40_058_590, -10, 40_058_610, 10, 1],
  ] as const) {
    expect(() => core.ammannBeenker(...args)).toThrow(/invalid, ambiguous or exceeds resource limits/);
  }
});

it.skipIf(!nativeBuilt)('explicitly refuses invalid or oversized periodic calls', async () => {
  const core = await initializeNativeCore();
  for (const args of [
    [10, 0, 1, -1, -1, 1, 1, 30],
    [0.5, 0, 1, -1, -1, 1, 1, 30],
    [1, 3, 1, -1, -1, 1, 1, 30],
    [3, 0, -0.1, -1, -1, 1, 1, 30],
    [0, 0, 1, NaN, -1, 1, 1, 30],
    [0, 0, 1, -1, -1, 1, 1, 0],
    [0, 0, 1, 1e30, 0, 1e30, 1, 30],
    [0, 0, 1, -1e6, -1e6, 1e6, 1e6, 1],
  ] as const) {
    expect(() => core.periodic(...args)).toThrow(/invalid or exceeds resource limits/);
  }
});

it.skipIf(!nativeBuilt)('handles large safe lattice indices without integer saturation', async () => {
  const core = await initializeNativeCore();
  const x = 999_999_999_970;
  const request: PeriodicGeneratorRequest = {
    tiling: 'square',
    bounds: { minX: x, minY: -2, maxX: x + 3, maxY: 2 },
    tileSize: 1,
  };
  const values = core.periodic(0, 0, 1, x, -2, x + 3, 2, 1);
  expect(values.every(Number.isFinite)).toBe(true);
  const tiles = decodeGeneratorBuffer(values, request);
  expect(tiles.length).toBeGreaterThan(0);
  expect(tiles.every((tile) => tile.vertices.every((vertex) =>
    vertex.x > x - 20 && vertex.x < x + 20))).toBe(true);
  expect(() => core.periodic(0, 0, 1, 1e12 + 10, 0, 1e12 + 11, 1, 1))
    .toThrow(/invalid or exceeds resource limits/);
});
