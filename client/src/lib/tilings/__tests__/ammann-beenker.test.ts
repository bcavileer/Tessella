import { describe, expect, it } from 'vitest';
import { Bounds } from '../geometry';
import { getTiling } from '../index';
import { anglesMatch, checkCoverage, polygonAngles, expectDiskGeometry } from './helpers';

const BOUNDS: Bounds = { minX: -300, minY: -300, maxX: 300, maxY: 300 };
const CORE: Bounds = { minX: -200, minY: -200, maxX: 200, maxY: 200 };

describe('Ammann-Beenker tiling', () => {
  it('covers the plane without gaps or overlaps', async () => {
    const tiles = await getTiling('ammann-beenker').generate(BOUNDS, 40, {});
    expect(tiles.length).toBeGreaterThan(50);
    const coverage = checkCoverage(tiles, CORE, 1500);
    expectDiskGeometry(tiles, CORE);
    expect(coverage.sampled).toBeGreaterThan(800);
    expect(
      coverage.gaps,
      `gaps e.g. ${JSON.stringify(coverage.gaps[0])}`
    ).toHaveLength(0);
    expect(
      coverage.overlaps,
      `overlaps e.g. ${JSON.stringify(coverage.overlaps[0])}`
    ).toHaveLength(0);
  });

  it('consists only of squares and 45° rhombi with unit edge length', async () => {
    const tiles = await getTiling('ammann-beenker').generate(BOUNDS, 40, {});
    let squares = 0;
    let rhombi = 0;
    for (const t of tiles) {
      const angles = polygonAngles(t.vertices);
      if (anglesMatch(angles, [90, 90, 90, 90], 0.01)) squares++;
      else if (anglesMatch(angles, [45, 45, 135, 135], 0.01)) rhombi++;
      else throw new Error(`unexpected tile angles ${angles}`);
      // All edges must have the same length (tileSize).
      for (let i = 0; i < 4; i++) {
        const a = t.vertices[i];
        const b = t.vertices[(i + 1) % 4];
        expect(Math.hypot(a.x - b.x, a.y - b.y)).toBeCloseTo(40, 6);
      }
    }
    expect(squares).toBeGreaterThan(10);
    expect(rhombi).toBeGreaterThan(10);
  });

  it('uses the exact window by default and changes only part of the patch for a small phason move', async () => {
    const tiling = getTiling('ammann-beenker');
    const baseline = await tiling.generate(BOUNDS, 40, {});
    const explicit = await tiling.generate(BOUNDS, 40, { ammannConstruction: 'cut-and-project' });
    const moved = await tiling.generate(BOUNDS, 40, { phasonX: 1000 });
    const keys = (tiles: typeof baseline) => new Set(tiles.map((tile) =>
      JSON.stringify([tile.colorIndex, tile.vertices])));
    const original = keys(baseline);
    const shifted = keys(moved);
    expect(keys(explicit)).toEqual(original);
    const retained = [...original].filter((key) => shifted.has(key)).length;
    expect(retained).toBeGreaterThan(0);
    expect(retained).toBeLessThan(original.size);
  });
});
