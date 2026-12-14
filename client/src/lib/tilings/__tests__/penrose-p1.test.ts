import { describe, expect, it } from 'vitest';
import { Bounds } from '../geometry';
import { getTiling } from '../index';
import { checkCoverage, expectDiskGeometry } from './helpers';

const BOUNDS: Bounds = { minX: -300, minY: -300, maxX: 300, maxY: 300 };
const CORE: Bounds = { minX: -200, minY: -200, maxX: 200, maxY: 200 };

describe('Penrose P1 registry integration', () => {
  it('routes P1 requests to the native generator and returns all four tile shapes', async () => {
    const tiles = await getTiling('penrose').generate(BOUNDS, 40, {
      penroseType: 'P1',
      iterations: 4,
    });

    expect(tiles.length).toBeGreaterThan(50);
    expect(new Set(tiles.map((tile) => tile.vertices.length))).toEqual(new Set([4, 5, 7, 10]));
    const coverage = checkCoverage(tiles, CORE, 1500);
    expectDiskGeometry(tiles, CORE);
    expect(coverage.gaps).toEqual([]);
    expect(coverage.overlaps).toEqual([]);
  });
});
