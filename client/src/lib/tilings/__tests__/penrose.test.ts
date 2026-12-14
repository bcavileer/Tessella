import { describe, expect, it } from 'vitest';
import { DEFAULT_MOTION, DEFAULT_PALETTE } from '@/lib/creative';
import { generateSceneAsync } from '@/lib/tilings/tiling-algorithms';
import { INITIAL_STATE } from '@/lib/permalink';
import { Tile } from '@/types/tiling';
import { Bounds } from '../geometry';
import { getTiling } from '../index';
import { initialWheel, planPenroseSubdivision } from '../penrose-planning';
import { anglesMatch, checkCoverage, checkEdgeToEdge, polygonAngles, expectDiskGeometry } from './helpers';

const BOUNDS: Bounds = { minX: -300, minY: -300, maxX: 300, maxY: 300 };
const CORE: Bounds = { minX: -200, minY: -200, maxX: 200, maxY: 200 };

function tileKey(tile: Tile): string {
  const vertices = tile.vertices
    .map(({ x, y }) => `${Math.round(x * 1e4)},${Math.round(y * 1e4)}`)
    .sort()
    .join(';');
  return `${tile.colorIndex}:${vertices}`;
}

function interiorTiles(tiles: Tile[], bounds: Bounds): Tile[] {
  return tiles.filter((tile) => tile.vertices.every(({ x, y }) =>
    x > bounds.minX && x < bounds.maxX && y > bounds.minY && y < bounds.maxY
  ));
}

async function generate(bounds: Bounds, variant: 'P2' | 'P3', tileSize = 40) {
  return getTiling('penrose').generate(bounds, tileSize, {
    penroseType: variant,
    iterations: 4,
  });
}

describe('Penrose subdivision planning', () => {
  it.each(['P2', 'P3'] as const)('creates a deterministic nested %s seed', (variant) => {
    const plan = planPenroseSubdivision(BOUNDS, 40, { iterations: 4 }, variant);
    const repeated = planPenroseSubdivision(BOUNDS, 40, { iterations: 4 }, variant);
    expect(plan).toEqual(repeated);
    expect(plan.steps % 2).toBe(1);
    expect(plan.initial).toEqual(initialWheel(plan.radius, variant, plan.rotation));
    expect(plan.initial).toHaveLength(10);
    expect(plan.radius).toBeGreaterThan(plan.edge);
    expect(plan.paddedBounds.minX).toBeLessThan(BOUNDS.minX);
    expect(plan.paddedBounds.maxX).toBeGreaterThan(BOUNDS.maxX);
  });
});

describe('native Penrose tilings', () => {
  for (const variant of ['P3', 'P2'] as const) {
    it(`${variant} covers the plane with matched edges and no gaps or overlaps`, async () => {
      const tiles = await generate(BOUNDS, variant);
      expect(tiles.length).toBeGreaterThan(50);
      const coverage = checkCoverage(tiles, CORE, 1500);
      expectDiskGeometry(tiles, CORE);
      expect(coverage.sampled).toBeGreaterThan(800);
      expect(coverage.gaps, `${variant} gaps: ${JSON.stringify(coverage.gaps[0])}`).toEqual([]);
      expect(coverage.overlaps, `${variant} overlaps: ${JSON.stringify(coverage.overlaps[0])}`).toEqual([]);
      const edges = checkEdgeToEdge(tiles, CORE, 1e-4);
      expect(edges.interiorEdges).toBeGreaterThan(0);
      expect(edges.mismatched).toEqual([]);
    });

    it(`${variant} retains the same interior tiles as the view grows or shifts`, async () => {
      const boundsList: Bounds[] = [
        { minX: -1000, minY: -400, maxX: 1000, maxY: 400 },
        { minX: -1400, minY: -400, maxX: 1400, maxY: 400 },
        { minX: -3800, minY: -400, maxX: 3800, maxY: 400 },
        { minX: -990, minY: -400, maxX: 1010, maxY: 400 },
      ];
      const core = { minX: -900, minY: -300, maxX: 900, maxY: 300 };
      const keys: string[][] = [];
      for (const bounds of boundsList) {
        keys.push(interiorTiles(await generate(bounds, variant, 55), core).map(tileKey).sort());
      }
      expect(keys[0].length).toBeGreaterThan(50);
      expect(keys[1]).toEqual(keys[0]);
      expect(keys[2]).toEqual(keys[0]);
      expect(keys[3]).toEqual(keys[0]);

      for (const origin of [100_000, 999_999_000, -1_000_000_000]) {
        const far = { minX: origin, minY: origin, maxX: origin + 800, maxY: origin + 600 };
        const shifted = { ...far, minX: far.minX + 10, maxX: far.maxX + 10 };
        const farCore = {
          minX: origin + 100, minY: origin + 100,
          maxX: origin + 700, maxY: origin + 500,
        };
        const firstTiles = await generate(far, variant, 55);
        const first = interiorTiles(firstTiles, farCore).map(tileKey).sort();
        const second = interiorTiles(await generate(shifted, variant, 55), farCore)
          .map(tileKey).sort();
        expect(first.length).toBeGreaterThan(20);
        expect(second).toEqual(first);
      }
    }, 120_000);

    it(`${variant} retains visible tiles and colors across zoom, rotation and resize`, async () => {
      const options = {
        ...INITIAL_STATE,
        colorScheme: 'custom' as const,
        customPalette: { ...DEFAULT_PALETTE, mapping: 'tile' as const },
        patternParams: { penroseType: variant, iterations: 4 },
      };
      const core = { minX: 250, minY: 200, maxX: 450, maxY: 350 };
      const colors = async (zoomLevel: number, rotation: number, width: number, height: number) =>
        (await generateSceneAsync(
          'penrose', { ...options, zoomLevel, rotation }, width, height,
        )).filter(({ tile }) => interiorTiles([tile], core).length)
          .map(({ tile, color }) => `${tileKey(tile)}:${color}`).sort();
      const original = await colors(1, 0, 800, 600);
      expect(original.length).toBeGreaterThan(3);
      expect(await colors(1.5, 0, 800, 600)).toEqual(original);
      expect(await colors(1, 45, 800, 600)).toEqual(original);
      expect(await colors(1, 0, 900, 700)).toEqual(original);
    });

    it(`${variant} keeps visible tiles across the former adaptive zoom boundary`, async () => {
      const options = {
        ...INITIAL_STATE,
        patternParams: { penroseType: variant, iterations: 4 },
      };
      const core = { minX: 100, minY: 100, maxX: 700, maxY: 500 };
      const tilesAt = async (zoomLevel: number) => (await generateSceneAsync(
        'penrose', { ...options, zoomLevel }, 800, 600,
      )).filter(({ tile }) => interiorTiles([tile], core).length)
        .map(({ tile }) => tileKey(tile)).sort();
      const before = await tilesAt(0.2507);
      expect(before.length).toBeGreaterThan(50);
      expect(await tilesAt(0.2508)).toEqual(before);
    });
  }

  it('generates only thin and thick rhombi for P3', async () => {
    const tiles = await generate(BOUNDS, 'P3');
    const quads = tiles.filter((tile) => tile.vertices.length === 4);
    expect(quads.length / tiles.length).toBeGreaterThan(0.95);
    for (const tile of quads.slice(0, 500)) {
      const angles = polygonAngles(tile.vertices);
      const thin = anglesMatch(angles, [36, 36, 144, 144], 0.1);
      const thick = anglesMatch(angles, [72, 72, 108, 108], 0.1);
      expect(thin || thick, `angles ${angles.map((angle) => angle.toFixed(1))}`).toBe(true);
    }
  });

  it('generates kites and darts for P2', async () => {
    const tiles = await generate(BOUNDS, 'P2');
    const quads = tiles.filter((tile) => tile.vertices.length === 4);
    expect(quads.length / tiles.length).toBeGreaterThan(0.95);
    for (const tile of quads.slice(0, 500)) {
      const angles = polygonAngles(tile.vertices);
      const kite = anglesMatch(angles, [72, 72, 72, 144], 0.1);
      const dart = anglesMatch(angles, [36, 36, 72, 144], 0.1);
      expect(kite || dart, `angles ${angles.map((angle) => angle.toFixed(1))}`).toBe(true);
    }
  });

  it('respects the detail level parameter', async () => {
    const tiling = getTiling('penrose');
    const coarse = await tiling.generate(BOUNDS, 40, { penroseType: 'P3', iterations: 2 });
    const fine = await tiling.generate(BOUNDS, 40, { penroseType: 'P3', iterations: 6 });
    expect(fine.length).toBeGreaterThan(coarse.length * 2);
  });

  it('retains staggered tile colors after buffer regeneration', async () => {
    const options = {
      ...INITIAL_STATE,
      colorScheme: 'custom' as const,
      customPalette: { ...DEFAULT_PALETTE, mapping: 'tile' as const },
      motion: { ...DEFAULT_MOTION, colors: 'staggered' as const, colorPhase: 0.3 },
      patternParams: { penroseType: 'P3' as const, iterations: 4 },
    };
    const core = { minX: 610, minY: 0, maxX: 800, maxY: 600 };
    const colors = async (panX: number) => (await generateSceneAsync(
      'penrose', { ...options, panX }, 800, 600, 600, 450,
    )).filter(({ tile }) => interiorTiles([tile], core).length)
      .map(({ tile, color }) => `${tileKey(tile)}:${color}`)
      .sort();
    const original = await colors(0);
    expect(original.length).toBeGreaterThan(10);
    expect(await colors(-610)).toEqual(original);
    expect(await colors(0)).toEqual(original);
  });
});
