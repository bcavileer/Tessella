import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { expect, it } from 'vitest';
import {
  BROWSER_MAX_PERIODIC_CELLS,
  initializeNativeCore,
  instantiateNativeCore,
  NativeGeneratorLimitError,
  setNativeCoreLoader,
} from '@/lib/native/lean-native';
import { useNativeNodeHost } from '@/lib/native/lean-native-node';
import {
  AmmannBeenkerGeneratorRequest,
  decodeGeneratorBuffer,
  filterGeneratorBuffer,
  PeriodicGeneratorRequest,
} from '../generator-boundary';
import { nativeGeneratorBackend } from '../generator-backends';
import { getTiling } from '../index';
import { checkCoverage, checkEdgeToEdge, expectDiskGeometry } from './helpers';

const wasmPath = path.join(process.cwd(), 'generated', 'lean-native', 'tessella-core.wasm');
const nativeBuilt = existsSync(wasmPath);
if (!nativeBuilt && process.env.TESSELLA_REQUIRE_NATIVE === '1') {
  throw new Error('generated/lean-native/tessella-core.wasm is missing; run npm run build:wasm.');
}

useNativeNodeHost();

it.skipIf(!nativeBuilt).each([
  [1000059040, -999980320, 1000059100, -999980260, 10],
  [1000045120, -999984960, 1000045360, -999984720, 40],
])('pins the known multigrid refusal at (%s, %s)', async (minX, minY, maxX, maxY, tileSize) => {
  const core = await initializeNativeCore();
  expect(() => core.ammannBeenker(minX, minY, maxX, maxY, tileSize)).toThrow(NativeGeneratorLimitError);
  const bounds = { minX, minY, maxX, maxY };
  const request: AmmannBeenkerGeneratorRequest = { tiling: 'ammann-beenker', bounds, tileSize };
  const tiles = decodeGeneratorBuffer(
    core.ammannBeenkerWindow(minX, minY, maxX, maxY, tileSize, 1801, 2204, 3403, 2602), request,
  ).map((tile) => ({
    ...tile,
    center: { x: tile.center.x - minX, y: tile.center.y - minY },
    vertices: tile.vertices.map(({ x, y }) => ({ x: x - minX, y: y - minY })),
  }));
  expect(tiles.length).toBeGreaterThan(0);
  expectDiskGeometry(tiles, {
    minX: tileSize / 2, minY: tileSize / 2,
    maxX: maxX - minX - tileSize / 2, maxY: maxY - minY - tileSize / 2,
  }, 1e-5);
});

const bounds = { minX: -93.25, minY: -67.25, maxX: 104.25, maxY: 72.25 };
const squareRequest: PeriodicGeneratorRequest = {
  tiling: 'square',
  bounds,
  tileSize: 30,
};

it.skipIf(!nativeBuilt)('loads the compiled Lean core and generates periodic records', async () => {
  const module = await WebAssembly.compile(readFileSync(wasmPath));
  const core = await instantiateNativeCore(module);
  expect(core.periodic(0, 0, 1, -30, -30, 30, 30, 30).length).toBeGreaterThan(0);
});

it.skipIf(!nativeBuilt)('generates truncated-trihexagonal tiles through periodic ID 10', async () => {
  const request: PeriodicGeneratorRequest = {
    tiling: 'truncated-trihexagonal',
    bounds,
    tileSize: 30,
  };
  const tiles = decodeGeneratorBuffer(await nativeGeneratorBackend.generate(request), request);
  expect(tiles.length).toBeGreaterThan(0);
  expect(new Set(tiles.map(({ colorIndex, vertices }) => `${colorIndex}:${vertices.length}`)))
    .toEqual(new Set(['0:6', '1:4', '2:12']));
});

it('propagates native module load errors without falling back', async () => {
  setNativeCoreLoader(() => Promise.reject(new Error('native module unavailable')));
  try {
    await expect(getTiling('square').generate(bounds, 30, {}))
      .rejects.toThrow('native module unavailable');
  } finally {
    useNativeNodeHost();
  }
});

it('rejects records with invalid kinds, shapes, or coordinates', () => {
  expect(() => decodeGeneratorBuffer(
    [1, 4, 0, 0, 1, 0, 1, 1, 0, 1],
    squareRequest,
  )).toThrow(/malformed/);
  expect(() => decodeGeneratorBuffer(
    [0, 8, ...Array(16).fill(0)],
    { tiling: 'penrose-p2', bounds, tileSize: 30, detail: 4 },
  )).toThrow(/malformed/);
  expect(() => decodeGeneratorBuffer(
    [0, 4, 0, 0, 1, 0, 1, Number.NaN, 0, 1],
    squareRequest,
  )).toThrow(/non-finite/);
});

it('filters flat records in place and preserves square edge semantics', () => {
  const request: PeriodicGeneratorRequest = {
    tiling: 'square',
    bounds: { minX: 0, minY: 0, maxX: 1, maxY: 1 },
    tileSize: 1,
  };
  const touching = [0, 4, -1, 0, 0, 0, 0, 1, -1, 1];
  const inside = [0, 4, 0, 0, 1, 0, 1, 1, 0, 1];
  const values = Float64Array.from([...touching, ...inside]);
  expect(Array.from(filterGeneratorBuffer(values, request))).toEqual(inside);
  expect(() => filterGeneratorBuffer(
    Float64Array.from([...inside, 0, 4, 0]),
    request,
  )).toThrow(/malformed/);
});

it.skipIf(!nativeBuilt)('keeps Wasm linear memory flat across repeated calls', async () => {
  const core = await initializeNativeCore();
  const calls = [
    ...Array.from({ length: 11 }, (_, tiling) =>
      () => core.periodic(tiling, 0, 1, -320, -240, 320, 240, 30)),
    () => core.ammannBeenker(-320, -240, 320, 240, 30),
    () => core.penroseP1(40, 4, -300, -300, 300, 300),
    () => core.penroseP2(1000, 0, 7, -0.3, -0.3, 0.3, 0.3),
    () => core.penroseP3(1000, 0, 7, -0.3, -0.3, 0.3, 0.3),
  ];
  for (const call of calls) {
    for (let i = 0; i < 5; i++) call();
    const settled = core.memoryBytes();
    for (let i = 0; i < 40; i++) call();
    expect(core.memoryBytes() - settled).toBeLessThanOrEqual(1 << 20);
  }
});

it.skipIf(!nativeBuilt)('keeps Wasm memory flat on high-precision paths', async () => {
  const core = await initializeNativeCore();
  const calls = [
    () => core.penroseP1(55, 19, 1e9, -1e9, 1e9 + 60, -1e9 + 60),
    () => core.penroseP2(2_971_018_655, 1, 37, 0.3, -0.3, 0.30000003, -0.29999997),
    () => core.penroseP3(2_971_018_655, 1, 37, 0.3, -0.3, 0.30000003, -0.29999997),
  ];
  for (const call of calls) {
    for (let i = 0; i < 3; i++) expect(call().length).toBeGreaterThan(0);
    const settled = core.memoryBytes();
    for (let i = 0; i < 10; i++) expect(call().length).toBeGreaterThan(0);
    expect(core.memoryBytes() - settled).toBeLessThanOrEqual(1 << 20);
  }
}, 120_000);

it.skipIf(!nativeBuilt).each(['penrose-p2', 'penrose-p3'] as const)(
  '%s preserves fine geometry at a distant viewport',
  async (tiling) => {
    const originX = 1e9;
    const originY = -1e9;
    const request = {
      tiling,
      bounds: { minX: originX, minY: originY, maxX: originX + 30, maxY: originY + 30 },
      tileSize: 10,
      detail: 7,
    };
    const tiles = decodeGeneratorBuffer(await nativeGeneratorBackend.generate(request), request)
      .map((tile) => ({
        ...tile,
        center: { x: tile.center.x - originX, y: tile.center.y - originY },
        vertices: tile.vertices.map(({ x, y }) => ({ x: x - originX, y: y - originY })),
      }));
    const interior = { minX: 3, minY: 3, maxX: 27, maxY: 27 };
    expectDiskGeometry(tiles, interior, 1e-4);
    expect(tiles.length).toBeGreaterThan(50);
    const edges = checkEdgeToEdge(tiles, interior, 1e-4);
    expect(edges.interiorEdges).toBeGreaterThan(0);
    expect(edges.mismatched).toEqual([]);
    const coverage = checkCoverage(tiles, interior, 1000, 1e-4);
    expect(coverage.sampled).toBeGreaterThan(900);
    expect(coverage.gaps).toEqual([]);
    expect(coverage.overlaps).toEqual([]);
    if (tiling === 'penrose-p3') {
      const edge = 10 / (((1 + Math.sqrt(5)) / 2) ** 3);
      for (const tile of tiles.filter((item) => item.vertices.length === 4)) {
        for (let i = 0; i < 4; i++) {
          const a = tile.vertices[i];
          const b = tile.vertices[(i + 1) % 4];
          expect(Math.abs(Math.hypot(a.x - b.x, a.y - b.y) - edge)).toBeLessThan(1e-4);
        }
      }
    }
  },
  120_000,
);

it.skipIf(!nativeBuilt)('preserves Ammann-Beenker coverage in translated viewports', async () => {
  for (const bounds of [
    { minX: 28.125, minY: -184.125, maxX: 130.125, maxY: -67.125 },
    { minX: -100063.125, minY: 100019.125, maxX: -99943.125, maxY: 100107.125 },
  ]) {
    const request: AmmannBeenkerGeneratorRequest = { tiling: 'ammann-beenker', bounds, tileSize: 30 };
    const tiles = decodeGeneratorBuffer(await nativeGeneratorBackend.generate(request), request);
    const interior = {
      minX: bounds.minX + (bounds.maxX - bounds.minX) * 0.25,
      minY: bounds.minY + (bounds.maxY - bounds.minY) * 0.25,
      maxX: bounds.maxX - (bounds.maxX - bounds.minX) * 0.25,
      maxY: bounds.maxY - (bounds.maxY - bounds.minY) * 0.25,
    };
    expect(tiles.length).toBeGreaterThan(0);
    const edges = checkEdgeToEdge(tiles, interior, 1e-7);
    expect(edges.interiorEdges).toBeGreaterThan(0);
    expect(edges.mismatched).toEqual([]);
    const coverage = checkCoverage(tiles, interior, 256, 1e-7);
    expect(coverage.sampled).toBeGreaterThan(200);
    expect(coverage.gaps).toEqual([]);
    expect(coverage.overlaps).toEqual([]);
  }
});

it.skipIf(!nativeBuilt)('matches multigrid tiles with the default exact window', async () => {
  const core = await initializeNativeCore();
  for (const bounds of [
    { minX: -270, minY: -210, maxX: 270, maxY: 210 },
    { minX: 1200, minY: -1650, maxX: 1740, maxY: -1230 },
    { minX: -30090, minY: 60030, maxX: -29700, maxY: 60360 },
  ]) {
    const request: AmmannBeenkerGeneratorRequest = { tiling: 'ammann-beenker', bounds, tileSize: 30 };
    const records = (values: Float64Array) => decodeGeneratorBuffer(
      filterGeneratorBuffer(values, request), request,
    ).map((tile) => JSON.stringify([
      tile.colorIndex, ...tile.vertices.flatMap(({ x, y }) => [x, y]),
    ])).sort();
    const { minX, minY, maxX, maxY } = bounds;
    expect(records(core.ammannBeenkerWindow(
      minX, minY, maxX, maxY, 30, 1801, 2204, 3403, 2602,
    ))).toEqual(records(core.ammannBeenker(minX, minY, maxX, maxY, 30)));
  }
});

it.skipIf(!nativeBuilt)('matches an independent projected-window reference', async () => {
  const core = await initializeNativeCore();
  const bounds = { minX: -60, minY: -60, maxX: 60, maxY: 60 };
  const request: AmmannBeenkerGeneratorRequest = { tiling: 'ammann-beenker', bounds, tileSize: 30 };
  const c = Math.SQRT1_2;
  const directions = [[1, 0], [c, c], [0, 1], [-c, c]];
  const normalize = (values: Float64Array) => decodeGeneratorBuffer(
    filterGeneratorBuffer(values, request), request,
  ).map(tile => JSON.stringify([
    tile.colorIndex, ...tile.vertices.flatMap(({ x, y }) => [x.toFixed(6), y.toFixed(6)]),
  ])).sort();

  for (const shift of [[1801, 2204, 3403, 2602], [2801, 2204, 1403, 2602]] as const) {
    const accepted = ([n0, n1, n2, n3]: number[]) => {
      const m = [n0, n1, n2, n3].map((n, i) => n + shift[i] / 10000);
      const x = m[0] - c * m[1] + c * m[3];
      const y = c * m[1] - m[2] + c * m[3];
      return -1 < y && y < 2 * c && -1 < x + y && x + y < 1 + 2 * c &&
        -c < x && x < 1 + c && -2 * c < x - y && x - y < 2;
    };
    const expected: number[] = [];
    for (let n0 = -7; n0 <= 7; n0++) for (let n1 = -7; n1 <= 7; n1++) {
      for (let n2 = -7; n2 <= 7; n2++) for (let n3 = -7; n3 <= 7; n3++) {
        const n = [n0, n1, n2, n3];
        if (!accepted(n)) continue;
        const x = 30 * (n0 + c * (n1 - n3));
        const y = 30 * (n2 + c * (n1 + n3));
        for (let k = 0; k < 4; k++) for (let l = k + 1; l < 4; l++) {
          const corner = (dk: number, dl: number) =>
            n.map((v, i) => v + (i === k ? dk : 0) + (i === l ? dl : 0));
          if (!accepted(corner(1, 0)) || !accepted(corner(0, 1)) || !accepted(corner(1, 1))) continue;
          const [kx, ky] = directions[k].map(v => 30 * v);
          const [lx, ly] = directions[l].map(v => 30 * v);
          expected.push(l - k === 2 ? 0 : 1, 4,
            x, y, x + kx, y + ky, x + kx + lx, y + ky + ly, x + lx, y + ly);
        }
      }
    }
    expect(normalize(core.ammannBeenkerWindow(-60, -60, 60, 60, 30, ...shift)))
      .toEqual(normalize(Float64Array.from(expected)));
  }
});

it.skipIf(!nativeBuilt)('covers sampled viewports at singular and shifted exact windows', async () => {
  const core = await initializeNativeCore();
  const bounds = { minX: -300, minY: -300, maxX: 300, maxY: 300 };
  const request: AmmannBeenkerGeneratorRequest = { tiling: 'ammann-beenker', bounds, tileSize: 30 };
  const interior = { minX: -200, minY: -200, maxX: 200, maxY: 200 };
  for (const shift of [
    [0, 0, 0, 0], [5000, 5000, 5000, 5000], [11801, 2204, -16597, 2602],
  ] as const) {
    const tiles = decodeGeneratorBuffer(filterGeneratorBuffer(core.ammannBeenkerWindow(
      bounds.minX, bounds.minY, bounds.maxX, bounds.maxY, 30, ...shift,
    ), request), request);
    const edges = checkEdgeToEdge(tiles, interior, 1e-7);
    const coverage = checkCoverage(tiles, interior, 500, 1e-7);
    expect(edges.interiorEdges).toBeGreaterThan(0);
    expect(edges.mismatched).toEqual([]);
    expect(coverage.sampled).toBeGreaterThan(400);
    expect(coverage.gaps).toEqual([]);
    expect(coverage.overlaps).toEqual([]);
  }
});

it.skipIf(!nativeBuilt)('covers distant viewports with large window shifts', async () => {
  const core = await initializeNativeCore();
  const originX = 10_000_000;
  const originY = -10_000_000;
  const bounds = { minX: originX - 150, minY: originY - 150, maxX: originX + 150, maxY: originY + 150 };
  const request: AmmannBeenkerGeneratorRequest = { tiling: 'ammann-beenker', bounds, tileSize: 30 };
  const interior = { minX: -100, minY: -100, maxX: 100, maxY: 100 };
  for (const shift of [
    [2_000_000_000, -2_000_000_000, 2_000_000_000, -2_000_000_000],
    [-1_999_999_999, 1_234_567_890, -987_654_321, 1_999_999_999],
  ] as const) {
    const tiles = decodeGeneratorBuffer(filterGeneratorBuffer(core.ammannBeenkerWindow(
      bounds.minX, bounds.minY, bounds.maxX, bounds.maxY, 30, ...shift,
    ), request), request).map((tile) => ({
      ...tile,
      center: { x: tile.center.x - originX, y: tile.center.y - originY },
      vertices: tile.vertices.map(({ x, y }) => ({ x: x - originX, y: y - originY })),
    }));
    const edges = checkEdgeToEdge(tiles, interior, 1e-6);
    const coverage = checkCoverage(tiles, interior, 500, 1e-6);
    expect(edges.interiorEdges).toBeGreaterThan(0);
    expect(edges.mismatched).toEqual([]);
    expect(coverage.sampled).toBeGreaterThan(400);
    expect(coverage.gaps).toEqual([]);
    expect(coverage.overlaps).toEqual([]);
  }
});

it.skipIf(!nativeBuilt)('rejects invalid exact-window shifts and oversized requests', async () => {
  const core = await initializeNativeCore();
  for (const shift of [0.5, Number.NaN, Infinity, 2_000_000_001]) {
    expect(() => core.ammannBeenkerWindow(-30, -30, 30, 30, 30, shift, 0, 0, 0))
      .toThrow(NativeGeneratorLimitError);
  }
  expect(() => core.ammannBeenkerWindow(-1e6, -1e6, 1e6, 1e6, 1, 0, 0, 0, 0))
    .toThrow(NativeGeneratorLimitError);
});

it.skipIf(!nativeBuilt)('refuses invalid and oversized generator requests explicitly', async () => {
  const core = await initializeNativeCore();
  for (const args of [
    [Number.NaN, 4, -1, -1, 1, 1],
    [0, 4, -1, -1, 1, 1],
    [40, 0, -1, -1, 1, 1],
    [40, 25, -1, -1, 1, 1],
    [40, 4, 1, 1, -1, -1],
    [1, 16, -1e20, -1e20, 1e20, 1e20],
  ] as const) {
    expect(() => core.penroseP1(...args)).toThrow(/invalid, ambiguous or exceeds resource limits/);
  }
  for (const generate of [core.penroseP2, core.penroseP3]) {
    expect(generate(1000, 0, 5, 2, 2, 3, 3)).toHaveLength(0);
    expect(() => generate(1000, 0, 49, -1, -1, 1, 1)).toThrow(/invalid.*resource limits/);
    expect(() => generate(Number.NaN, 0, 5, -1, -1, 1, 1)).toThrow(/invalid.*resource limits/);
  }
  for (const args of [
    [Number.NaN, -1, 1, 1, 30],
    [1, 1, -1, -1, 30],
    [-1, -1, 1, 1, 0],
    [1e30, 0, 1e30, 1, 30],
    [-1e6, -1e6, 1e6, 1e6, 1],
  ] as const) {
    expect(() => core.ammannBeenker(...args))
      .toThrow(/invalid, ambiguous or exceeds resource limits/);
  }
  for (const args of [
    [11, 0, 1, -1, -1, 1, 1, 30],
    [0.5, 0, 1, -1, -1, 1, 1, 30],
    [1, 3, 1, -1, -1, 1, 1, 30],
    [3, 0, -0.1, -1, -1, 1, 1, 30],
    [0, 0, 1, Number.NaN, -1, 1, 1, 30],
    [0, 0, 1, -1, -1, 1, 1, 0],
    [0, 0, 1, 1e30, 0, 1e30, 1, 30],
    [0, 0, 1, -1e6, -1e6, 1e6, 1e6, 1],
  ] as const) {
    expect(() => core.periodic(...args)).toThrow(/invalid or exceeds resource limits/);
  }
});

it.skipIf(!nativeBuilt)('honors the host-supplied periodic cell limit', async () => {
  const wasm = readFileSync(wasmPath);
  const low = await instantiateNativeCore(wasm, { maxPeriodicCells: 1 });
  const high = await instantiateNativeCore(wasm, { maxPeriodicCells: 1000 });
  const args = [0, 0, 1, -30, -30, 30, 30, 30] as const;
  expect(() => low.periodic(...args)).toThrow(NativeGeneratorLimitError);
  expect(high.periodic(...args).length).toBeGreaterThan(0);
  await expect(instantiateNativeCore(wasm, { maxPeriodicCells: 0 })).rejects.toThrow(/cell limit/);
  await expect(instantiateNativeCore(wasm, { maxPeriodicCells: 1.5 })).rejects.toThrow(/cell limit/);
});

it.skipIf(!nativeBuilt)('accepts the reproduced 257,049-cell flat-hex view in browsers', async () => {
  const core = await initializeNativeCore();
  const values = core.periodic(2, 1, 1, -7562, -10099, 19442, 9065, 40);
  let candidates = 0;
  for (let offset = 0; offset < values.length; candidates++) {
    offset += 2 + values[offset + 1] * 2;
  }
  expect(candidates).toBe(257_049);
  expect(BROWSER_MAX_PERIODIC_CELLS).toBeGreaterThan(candidates);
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
