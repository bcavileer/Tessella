import { describe, expect, it } from 'vitest';
import { PatternParameters } from '@/types/tiling';
import { Bounds } from '../geometry';
import { squareTiling } from '../square';
import { triangularTiling } from '../triangular';
import { hexagonalTiling } from '../hexagonal';
import { truncatedSquareTiling } from '../truncated-square';
import { trihexagonalTiling } from '../trihexagonal';
import { elongatedTriangularTiling } from '../elongated-triangular';
import { snubHexagonalTiling } from '../snub-hexagonal';
import { truncatedHexagonalTiling } from '../truncated-hexagonal';
import { snubSquareTiling } from '../snub-square';
import { checkCoverage, checkEdgeToEdge } from './helpers';
import { TilingEntry } from '../types';

const BOUNDS: Bounds = { minX: -400, minY: -400, maxX: 400, maxY: 400 };
const CORE: Bounds = { minX: -250, minY: -250, maxX: 250, maxY: 250 };
const TILE_SIZE = 40;

function expectValidTiling(entry: TilingEntry, params: PatternParameters = {}) {
  const tiles = entry.generate(BOUNDS, TILE_SIZE, params);
  expect(tiles.length).toBeGreaterThan(10);

  const coverage = checkCoverage(tiles, CORE);
  expect(coverage.sampled).toBeGreaterThan(1000);
  expect(
    coverage.gaps,
    `${entry.id} has gaps, e.g. ${JSON.stringify(coverage.gaps[0])}`
  ).toHaveLength(0);
  expect(
    coverage.overlaps,
    `${entry.id} has overlapping tiles, e.g. ${JSON.stringify(coverage.overlaps[0])}`
  ).toHaveLength(0);

  const edges = checkEdgeToEdge(tiles, CORE);
  expect(edges.interiorEdges).toBeGreaterThan(50);
  expect(edges.mismatched, `${entry.id}: ${edges.mismatched[0]}`).toHaveLength(0);
}

describe('periodic tilings are valid tessellations', () => {
  it('square', () => {
    expectValidTiling(squareTiling);
  });

  it('triangular (all triangle types)', () => {
    expectValidTiling(triangularTiling, { triangleType: 'equilateral' });
    expectValidTiling(triangularTiling, { triangleType: 'isosceles' });
    expectValidTiling(triangularTiling, { triangleType: 'scalene' });
  });

  it('hexagonal (both orientations)', () => {
    expectValidTiling(hexagonalTiling, { hexOrientation: 'pointy' });
    expectValidTiling(hexagonalTiling, { hexOrientation: 'flat' });
  });

  it('truncated square (several truncation levels)', () => {
    expectValidTiling(truncatedSquareTiling, { truncationLevel: 1 });
    expectValidTiling(truncatedSquareTiling, { truncationLevel: 0.5 });
    expectValidTiling(truncatedSquareTiling, { truncationLevel: 0 });
  });

  it('trihexagonal (kagome)', () => {
    expectValidTiling(trihexagonalTiling);
  });

  it('elongated triangular', () => {
    expectValidTiling(elongatedTriangularTiling);
  });

  it('snub hexagonal (both chiralities)', () => {
    expectValidTiling(snubHexagonalTiling, { snubChirality: 'right' });
    expectValidTiling(snubHexagonalTiling, { snubChirality: 'left' });
  });

  it('keeps hexagons separated in both snub-hexagonal chiralities', () => {
    for (const snubChirality of ['right', 'left'] as const) {
      const tiles = snubHexagonalTiling.generate(BOUNDS, TILE_SIZE, { snubChirality });
      const centers = tiles.filter((tile) => tile.vertices.length === 6).map((tile) => tile.center);
      for (let i = 0; i < centers.length; i++) {
        for (let j = i + 1; j < centers.length; j++) {
          expect(Math.hypot(centers[i].x - centers[j].x, centers[i].y - centers[j].y))
            .toBeGreaterThanOrEqual(Math.sqrt(7) * TILE_SIZE - 1e-8);
        }
      }
    }
  });

  it('truncated hexagonal', () => {
    expectValidTiling(truncatedHexagonalTiling);
  });

  it('snub square (both chiralities)', () => {
    expectValidTiling(snubSquareTiling, { snubChirality: 'right' });
    expectValidTiling(snubSquareTiling, { snubChirality: 'left' });
  });
});

describe('generation respects bounds', () => {
  it('only generates tiles near the requested bounds', () => {
    const small: Bounds = { minX: 0, minY: 0, maxX: 200, maxY: 200 };
    const tiles = hexagonalTiling.generate(small, TILE_SIZE, {});
    // Oblique lattices may overshoot proportionally to the region size,
    // but generation must stay bounded (not the whole plane).
    const margin = 3 * (small.maxX - small.minX);
    for (const tile of tiles) {
      for (const v of tile.vertices) {
        expect(v.x).toBeGreaterThan(small.minX - margin);
        expect(v.x).toBeLessThan(small.maxX + margin);
        expect(v.y).toBeGreaterThan(small.minY - margin);
        expect(v.y).toBeLessThan(small.maxY + margin);
      }
    }
  });

  it('covers large bounds (zoomed far out)', () => {
    const large: Bounds = { minX: -4000, minY: -4000, maxX: 4000, maxY: 4000 };
    const core: Bounds = { minX: -3500, minY: -3500, maxX: 3500, maxY: 3500 };
    const tiles = squareTiling.generate(large, TILE_SIZE, {});
    const coverage = checkCoverage(tiles, core, 500);
    expect(coverage.gaps).toHaveLength(0);
  });
});
