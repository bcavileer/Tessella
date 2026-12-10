import { describe, expect, it } from 'vitest';
import { decodeLeanTiles } from '@/lib/lean-geometry-buffer';

describe('Lean geometry buffer', () => {
  it('decodes polygons and assigns stable shape colors', () => {
    const tiles = decodeLeanTiles([
      3, 3, 0, 0, 1, 0, 0, 1,
      4, 4, 2, 0, 3, 0, 3, 1, 2, 1,
      6, 6, 0, 0, 1, 0, 2, 1, 1, 2, 0, 2, -1, 1,
    ]);

    expect(tiles.map((tile) => tile.vertices.length)).toEqual([3, 4, 6]);
    expect(tiles.map((tile) => tile.colorIndex)).toEqual([2, 1, 0]);
    expect(tiles[0].center).toEqual({ x: 1 / 3, y: 1 / 3 });
  });

  it('rejects truncated and inconsistent buffers', () => {
    expect(() => decodeLeanTiles([3, 3, 0, 0])).toThrow(/malformed/);
    expect(() => decodeLeanTiles([4, 3, 0, 0, 1, 0, 0, 1])).toThrow(/malformed/);
    expect(() => decodeLeanTiles([3, 3, 0, Number.NaN, 1, 0, 0, 1])).toThrow(/invalid/);
  });
});
