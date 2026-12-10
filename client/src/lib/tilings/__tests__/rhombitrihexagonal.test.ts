import { beforeAll, describe, expect, it } from 'vitest';
import { useLeanNodeHost } from '@/lib/lean-geometry-node';
import { Bounds } from '../geometry';
import { rhombitrihexagonalTiling } from '../rhombitrihexagonal';
import { checkCoverage, checkEdgeToEdge } from './helpers';

const BOUNDS: Bounds = { minX: -400, minY: -400, maxX: 400, maxY: 400 };
const CORE: Bounds = { minX: -250, minY: -250, maxX: 250, maxY: 250 };

beforeAll(useLeanNodeHost);

describe('rhombitrihexagonal tiling', () => {
  it('has the same geometry from the Lean generator at multiple scales', async () => {
    for (const tileSize of [20, 40, 80]) {
      const tiles = await rhombitrihexagonalTiling.generate(BOUNDS, tileSize, {});
      const coverage = checkCoverage(tiles, CORE, 2_000);
      const edges = checkEdgeToEdge(tiles, CORE);

      expect(coverage.gaps).toEqual([]);
      expect(coverage.overlaps).toEqual([]);
      expect(edges.interiorEdges).toBeGreaterThan(50);
      expect(edges.mismatched).toEqual([]);
      expect(new Set(tiles.map((tile) => tile.vertices.length))).toEqual(new Set([3, 4, 6]));
    }
  });

  it('generates bounded translated patches', async () => {
    const bounds = { minX: 1_000, minY: -2_000, maxX: 1_120, maxY: -1_900 };
    const tiles = await rhombitrihexagonalTiling.generate(bounds, 30, {});
    expect(tiles.length).toBeGreaterThan(10);
    const margin = 12 * 30;
    for (const tile of tiles) {
      expect(tile.center.x).toBeGreaterThan(bounds.minX - margin);
      expect(tile.center.x).toBeLessThan(bounds.maxX + margin);
      expect(tile.center.y).toBeGreaterThan(bounds.minY - margin);
      expect(tile.center.y).toBeLessThan(bounds.maxY + margin);
    }
  });
});
