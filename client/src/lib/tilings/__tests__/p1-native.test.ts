import { existsSync } from 'node:fs';
import path from 'node:path';
import { expect, it } from 'vitest';
import { initializeNativeCore } from '@/lib/native/lean-native';
import { useNativeNodeHost } from '@/lib/native/lean-native-node';
import { Tile } from '@/types/tiling';
import { Bounds, bbox, boundsIntersect } from '../geometry';
import { decodeGeneratorBuffer, P1GeneratorRequest } from '../generator-boundary';
import { anglesMatch, checkCoverage, checkEdgeToEdge, polygonAngles, expectDiskGeometry } from './helpers';

const nativeBuilt = existsSync(
  path.join(process.cwd(), 'generated', 'lean-native', 'tessella-core.wasm'),
);
if (!nativeBuilt && process.env.TESSELLA_REQUIRE_NATIVE === '1') {
  throw new Error('generated/lean-native/tessella-core.wasm is missing; run npm run build:wasm.');
}

useNativeNodeHost();

function tileKeys(tiles: Tile[]): string[] {
  return tiles.map((tile) => JSON.stringify([tile.colorIndex, tile.vertices])).sort();
}

function pad(bounds: Bounds, amount: number): Bounds {
  return {
    minX: bounds.minX - amount,
    minY: bounds.minY - amount,
    maxX: bounds.maxX + amount,
    maxY: bounds.maxY + amount,
  };
}

it.skipIf(!nativeBuilt)('has matching edges and sampled coverage across P1 viewports', async () => {
  const core = await initializeNativeCore();
  for (const bounds of [
    { minX: -180, minY: -140, maxX: 180, maxY: 140 },
    { minX: 191.25, minY: -283.75, maxX: 371.25, maxY: -103.75 },
    { minX: -587.5, minY: 212.5, maxX: -407.5, maxY: 392.5 },
  ]) {
    const request: P1GeneratorRequest = { tiling: 'penrose-p1', bounds, tileSize: 20, detail: 4 };
    const tiles = decodeGeneratorBuffer(
      core.penroseP1(20, 7, bounds.minX, bounds.minY, bounds.maxX, bounds.maxY), request,
    );
    const angles: Record<number, number[]> = {
      4: [36, 36, 144, 144],
      5: [108, 108, 108, 108, 108],
      7: [36, 36, 36, 108, 108, 144, 144],
      10: [36, 36, 36, 36, 36, 108, 108, 108, 108, 108],
    };
    expect(new Set(tiles.map((tile) => tile.vertices.length))).toEqual(new Set([4, 5, 7, 10]));
    for (const tile of tiles) {
      expect(anglesMatch(polygonAngles(tile.vertices), angles[tile.vertices.length], 1e-6)).toBe(true);
      for (let i = 0; i < tile.vertices.length; i++) {
        const a = tile.vertices[i];
        const b = tile.vertices[(i + 1) % tile.vertices.length];
        expect(Math.hypot(a.x - b.x, a.y - b.y)).toBeCloseTo(20, 8);
      }
    }
    const inner = pad(bounds, -10);
    expectDiskGeometry(tiles, inner);
    const edges = checkEdgeToEdge(tiles, inner, 1e-6);
    expect(edges.interiorEdges).toBeGreaterThan(0);
    expect(edges.mismatched).toEqual([]);
    const coverage = checkCoverage(tiles, bounds, 2000, 1e-6);
    expect(coverage.sampled).toBeGreaterThan(1900);
    expect(coverage.gaps).toEqual([]);
    expect(coverage.overlaps).toEqual([]);
  }
});

it.skipIf(!nativeBuilt)('retains the same P1 viewport tiles when the pruning box is enlarged', async () => {
  const core = await initializeNativeCore();
  const edge = 20;
  const depth = 7;
  const seedBounds = { minX: -200, minY: -200, maxX: 200, maxY: 200 };
  const request: P1GeneratorRequest = {
    tiling: 'penrose-p1', bounds: seedBounds, tileSize: edge, detail: 4,
  };
  const generate = (bounds: Bounds) => decodeGeneratorBuffer(
    core.penroseP1(edge, depth, bounds.minX, bounds.minY, bounds.maxX, bounds.maxY), request,
  );
  const seed = generate(seedBounds);
  expect(seed.length).toBeGreaterThan(0);
  const vertex = seed[0].vertices[0];
  for (const bounds of [
    seedBounds,
    { minX: 190.25, minY: -280.75, maxX: 350.25, maxY: -120.75 },
    { minX: -550.5, minY: 200.5, maxX: -390.5, maxY: 360.5 },
    ...[-1e-8, 0, 1e-8].map((delta) => ({
      minX: vertex.x + delta, minY: vertex.y - 80,
      maxX: vertex.x + delta + 160, maxY: vertex.y + 80,
    })),
  ]) {
    const tight = generate(bounds).filter((tile) => boundsIntersect(bbox(tile.vertices), bounds));
    const padded = generate(pad(bounds, 100))
      .filter((tile) => boundsIntersect(bbox(tile.vertices), bounds));
    expect(tight.length).toBeGreaterThan(0);
    expect(tileKeys(tight)).toEqual(tileKeys(padded));
  }
});

it.skipIf(!nativeBuilt)('covers a central viewport through the maximum P1 depth', async () => {
  const core = await initializeNativeCore();
  const bounds = { minX: -100, minY: -100, maxX: 100, maxY: 100 };
  const request: P1GeneratorRequest = { tiling: 'penrose-p1', bounds, tileSize: 20, detail: 4 };
  for (const depth of [5, 10, 16, 24]) {
    const tiles = decodeGeneratorBuffer(
      core.penroseP1(20, depth, bounds.minX, bounds.minY, bounds.maxX, bounds.maxY), request,
    );
    expect(tiles.length).toBeGreaterThan(0);
    const coverage = checkCoverage(tiles, bounds, 1000, 1e-6);
    expect(coverage.sampled).toBeGreaterThan(950);
    expect(coverage.gaps).toEqual([]);
    expect(coverage.overlaps).toEqual([]);
  }
}, 120_000);

it.skipIf(!nativeBuilt)('preserves P1 geometry at a distant viewport', async () => {
  const core = await initializeNativeCore();
  const bounds = {
    minX: 1e9, minY: -1e9, maxX: 1e9 + 400, maxY: -1e9 + 300,
  };
  const request: P1GeneratorRequest = { tiling: 'penrose-p1', bounds, tileSize: 55, detail: 4 };
  const tiles = decodeGeneratorBuffer(
    core.penroseP1(55, 19, bounds.minX, bounds.minY, bounds.maxX, bounds.maxY), request,
  );
  expect(tiles.length).toBeGreaterThan(0);
  for (const tile of tiles) {
    for (let i = 0; i < tile.vertices.length; i++) {
      const a = tile.vertices[i];
      const b = tile.vertices[(i + 1) % tile.vertices.length];
      expect(Math.abs(Math.hypot(a.x - b.x, a.y - b.y) - 55)).toBeLessThan(1e-4);
    }
  }
  const coverage = checkCoverage(tiles, bounds, 1000, 1e-5);
  expect(coverage.sampled).toBeGreaterThan(950);
  expect(coverage.gaps).toEqual([]);
  expect(coverage.overlaps).toEqual([]);
});

it.skipIf(!nativeBuilt)('preserves fine P1 detail at the permitted pan limit', async () => {
  const core = await initializeNativeCore();
  const edge = 10 / (((1 + Math.sqrt(5)) / 2) ** 3);
  const bounds = { minX: 1e9, minY: -1e9, maxX: 1e9 + 30, maxY: -1e9 + 30 };
  const request: P1GeneratorRequest = { tiling: 'penrose-p1', bounds, tileSize: 10, detail: 7 };
  const tiles = decodeGeneratorBuffer(
    core.penroseP1(edge, 22, bounds.minX, bounds.minY, bounds.maxX, bounds.maxY), request,
  ).map((tile) => ({
    ...tile,
    center: { x: tile.center.x - 1e9, y: tile.center.y + 1e9 },
    vertices: tile.vertices.map(({ x, y }) => ({ x: x - 1e9, y: y + 1e9 })),
  }));
  expect(tiles.length).toBeGreaterThan(50);
  for (const tile of tiles) {
    for (let i = 0; i < tile.vertices.length; i++) {
      const a = tile.vertices[i];
      const b = tile.vertices[(i + 1) % tile.vertices.length];
      expect(Math.abs(Math.hypot(a.x - b.x, a.y - b.y) - edge)).toBeLessThan(1e-4);
    }
  }
  const interior = { minX: 3, minY: 3, maxX: 27, maxY: 27 };
  const coverage = checkCoverage(tiles, interior, 1000, 1e-4);
  expect(coverage.gaps).toEqual([]);
  expect(coverage.overlaps).toEqual([]);
});
