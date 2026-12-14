import { describe, expect, it } from 'vitest';
import { PatternParameters, TilingType } from '@/types/tiling';
import { Bounds } from '../geometry';
import { getTiling } from '../index';
import { checkCoverage, checkEdgeToEdge, expectDiskGeometry } from './helpers';

const BOUNDS: Bounds = { minX: -400, minY: -400, maxX: 400, maxY: 400 };
const CORE: Bounds = { minX: -250, minY: -250, maxX: 250, maxY: 250 };
const TILE_SIZE = 40;

async function expectValidTiling(id: TilingType, params: PatternParameters = {}) {
  const tiles = await getTiling(id).generate(BOUNDS, TILE_SIZE, params);
  expect(tiles.length).toBeGreaterThan(10);
  expectDiskGeometry(tiles, CORE);

  const coverage = checkCoverage(tiles, CORE);
  expect(coverage.sampled).toBeGreaterThan(1000);
  expect(
    coverage.gaps,
    `${id} has gaps, e.g. ${JSON.stringify(coverage.gaps[0])}`
  ).toHaveLength(0);
  expect(
    coverage.overlaps,
    `${id} has overlapping tiles, e.g. ${JSON.stringify(coverage.overlaps[0])}`
  ).toHaveLength(0);

  const edges = checkEdgeToEdge(tiles, CORE);
  expect(edges.interiorEdges).toBeGreaterThan(50);
  expect(edges.mismatched, `${id}: ${edges.mismatched[0]}`).toHaveLength(0);
}

describe('periodic tilings are valid tessellations', () => {
  it('square', async () => {
    await expectValidTiling('square');
  });

  it('triangular (all triangle types)', async () => {
    const symmetry = getTiling('triangular').symmetryGroup;
    expect(typeof symmetry).toBe('function');
    if (typeof symmetry !== 'function') throw new Error('Triangle symmetry must follow its parameters.');
    expect(symmetry({})).toBe('p6m');
    expect(symmetry({ triangleType: 'isosceles' })).toBe('cmm');
    expect(symmetry({ triangleType: 'scalene' })).toBe('p2');
    await expectValidTiling('triangular', { triangleType: 'equilateral' });
    await expectValidTiling('triangular', { triangleType: 'isosceles' });
    await expectValidTiling('triangular', { triangleType: 'scalene' });
  });

  it('hexagonal (both orientations)', async () => {
    await expectValidTiling('hexagonal', { hexOrientation: 'pointy' });
    await expectValidTiling('hexagonal', { hexOrientation: 'flat' });
  });

  it('truncated square (several truncation levels)', async () => {
    await expectValidTiling('truncated-square', { truncationLevel: 1 });
    await expectValidTiling('truncated-square', { truncationLevel: 0.5 });
    await expectValidTiling('truncated-square', { truncationLevel: 0 });
  });

  it('trihexagonal (kagome)', async () => {
    await expectValidTiling('trihexagonal');
  });

  it('elongated triangular', async () => {
    expect(getTiling('elongated-triangular').symmetryGroup).toBe('cmm');
    await expectValidTiling('elongated-triangular');
  });

  it('snub hexagonal (both chiralities)', async () => {
    await expectValidTiling('snub-hexagonal', { snubChirality: 'right' });
    await expectValidTiling('snub-hexagonal', { snubChirality: 'left' });
  });

  it('keeps hexagons separated in both snub-hexagonal chiralities', async () => {
    for (const snubChirality of ['right', 'left'] as const) {
      const tiles = await getTiling('snub-hexagonal').generate(BOUNDS, TILE_SIZE, { snubChirality });
      const centers = tiles.filter((tile) => tile.vertices.length === 6).map((tile) => tile.center);
      for (let i = 0; i < centers.length; i++) {
        for (let j = i + 1; j < centers.length; j++) {
          expect(Math.hypot(centers[i].x - centers[j].x, centers[i].y - centers[j].y))
            .toBeGreaterThanOrEqual(Math.sqrt(7) * TILE_SIZE - 1e-8);
        }
      }
    }
  });

  it('truncated hexagonal', async () => {
    await expectValidTiling('truncated-hexagonal');
  });

  it('snub square has one form and ignores handedness', async () => {
    await expectValidTiling('snub-square');
    const tile = (params: object) => getTiling('snub-square').generate(BOUNDS, TILE_SIZE, params);
    expect(await tile({ snubChirality: 'left' })).toEqual(await tile({}));
  });

  it('rhombitrihexagonal', async () => {
    await expectValidTiling('rhombitrihexagonal');
  });

  it('truncated trihexagonal (4.6.12)', async () => {
    await expectValidTiling('truncated-trihexagonal');
  });
});

describe('generation respects bounds', () => {
  it('only generates tiles near the requested bounds', async () => {
    const small: Bounds = { minX: 0, minY: 0, maxX: 200, maxY: 200 };
    const tiles = await getTiling('hexagonal').generate(small, TILE_SIZE, {});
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

  it('covers large bounds (zoomed far out)', async () => {
    const large: Bounds = { minX: -4000, minY: -4000, maxX: 4000, maxY: 4000 };
    const core: Bounds = { minX: -3500, minY: -3500, maxX: 3500, maxY: 3500 };
    const tiles = await getTiling('square').generate(large, TILE_SIZE, {});
    const coverage = checkCoverage(tiles, core, 500);
    expect(coverage.gaps).toHaveLength(0);
  });
});
