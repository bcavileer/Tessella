import { describe, expect, it } from 'vitest';
import { DEFAULT_MOTION, DEFAULT_PALETTE } from '@/lib/creative';
import { generateScene, sceneTileColor } from '@/lib/tiling-algorithms';
import { INITIAL_STATE } from '@/lib/permalink';
import { Tile } from '@/types/tiling';
import { bbox, Bounds, boundsIntersect, expandBounds } from '../geometry';
import { polygonArea, pointInPolygon } from '../geometry';
import {
  generatePenroseHalves,
  initialWheel,
  mergeHalves,
  mergeAndFilter,
  penroseTiling,
  planPenroseSubdivision,
  subdivideP2,
  subdivideP3,
} from '../penrose';
import { anglesMatch, checkCoverage, checkEdgeToEdge, polygonAngles } from './helpers';

const ACUTE = [36, 72, 72];
const GNOMON = [36, 36, 108];

function triVertices(t: { a: any; b: any; c: any }) {
  return [t.a, t.b, t.c];
}

function expectValidSubdivision(
  subdivide: typeof subdivideP3,
  parent: { type: 0 | 1; a: any; b: any; c: any }
) {
  const children = subdivide([parent]);
  const parentVerts = triVertices(parent);
  const parentArea = polygonArea(parentVerts);
  let childArea = 0;
  for (const child of children) {
    const verts = triVertices(child);
    const expected = child.type === 0 ? ACUTE : GNOMON;
    expect(
      anglesMatch(polygonAngles(verts), expected, 0.1),
      `child angles ${polygonAngles(verts).map((a) => a.toFixed(1))} != ${expected}`
    ).toBe(true);
    childArea += polygonArea(verts);
    // Child centroid must lie inside the parent.
    const cx = (verts[0].x + verts[1].x + verts[2].x) / 3;
    const cy = (verts[0].y + verts[1].y + verts[2].y) / 3;
    expect(pointInPolygon({ x: cx, y: cy }, parentVerts)).toBe(true);
  }
  expect(childArea).toBeCloseTo(parentArea, 6);
}

const PHI = (1 + Math.sqrt(5)) / 2;

// Reference parents: acute (apex 36°, legs φ·L) and gnomon (apex 108°).
const acuteParent = {
  type: 0 as const,
  a: { x: 0, y: 0 },
  b: { x: 100 * PHI, y: 0 },
  c: {
    x: 100 * PHI * Math.cos(Math.PI / 5),
    y: 100 * PHI * Math.sin(Math.PI / 5),
  },
};
const gnomonParent = {
  type: 1 as const,
  a: { x: 0, y: 0 },
  b: { x: 100, y: 0 },
  c: {
    x: 100 * Math.cos((3 * Math.PI) / 5),
    y: 100 * Math.sin((3 * Math.PI) / 5),
  },
};

describe('Penrose substitution rules', () => {
  it('uses the child vertices and ordering modeled by the Lean proofs', () => {
    const a = { x: 2, y: -3 }, b = { x: 7, y: 1 }, c = { x: -1, y: 6 };
    const t = 1 / PHI;
    const lerp = (p: typeof a, q: typeof a) => ({
      x: p.x + (q.x - p.x) * t,
      y: p.y + (q.y - p.y) * t,
    });
    const ab = lerp(a, b), ba = lerp(b, a), bc = lerp(b, c), ca = lerp(c, a);
    expect(subdivideP2([{ type: 0, a, b, c }])).toEqual([
      { type: 1, a: bc, b: ab, c: b },
      { type: 0, a: ab, b: a, c: bc },
      { type: 0, a: c, b: a, c: bc },
    ]);
    expect(subdivideP2([{ type: 1, a, b, c }])).toEqual([
      { type: 1, a: b, b: ca, c: a },
      { type: 0, a: ca, b: c, c: b },
    ]);
    expect(subdivideP3([{ type: 0, a, b, c }])).toEqual([
      { type: 0, a: c, b: ab, c: b },
      { type: 1, a: ab, b: c, c: a },
    ]);
    expect(subdivideP3([{ type: 1, a, b, c }])).toEqual([
      { type: 1, a: bc, b: c, c: a },
      { type: 1, a: ba, b: bc, c: b },
      { type: 0, a: bc, b: ba, c: a },
    ]);
  });

  it.each(['P2', 'P3'] as const)('plans %s waves from the same stable seed as CPU generation', (variant) => {
    const bounds = { minX: -200, minY: -150, maxX: 200, maxY: 150 };
    const plan = planPenroseSubdivision(bounds, 40, { iterations: 4 }, variant);
    let tris = plan.initial;
    const subdivide = variant === 'P3' ? subdivideP3 : subdivideP2;
    for (let i = 0; i < plan.steps; i++) {
      tris = subdivide(tris).filter((tri) => {
        const xs = [tri.a.x, tri.b.x, tri.c.x];
        const ys = [tri.a.y, tri.b.y, tri.c.y];
        return Math.max(...xs) >= plan.paddedBounds.minX &&
          Math.min(...xs) <= plan.paddedBounds.maxX &&
          Math.max(...ys) >= plan.paddedBounds.minY &&
          Math.min(...ys) <= plan.paddedBounds.maxY;
      });
    }
    expect(tris).toEqual(generatePenroseHalves(
      bounds, 40, { iterations: 4 }, variant,
    ).tris);
  });
  it('P3 subdivision conserves area and produces golden triangles', () => {
    expectValidSubdivision(subdivideP3, acuteParent);
    expectValidSubdivision(subdivideP3, gnomonParent);
  });

  it('P2 subdivision conserves area and produces golden triangles', () => {
    // P2 half tiles carry the apex as the 2nd vertex.
    expectValidSubdivision(subdivideP2, {
      type: 0,
      a: acuteParent.b,
      b: acuteParent.a,
      c: acuteParent.c,
    });
    expectValidSubdivision(subdivideP2, {
      type: 1,
      a: gnomonParent.b,
      b: gnomonParent.a,
      c: gnomonParent.c,
    });
  });

  it('initial wheels have correct triangle shapes', () => {
    for (const variant of ['P2', 'P3'] as const) {
      for (const t of initialWheel(100, variant)) {
        expect(anglesMatch(polygonAngles(triVertices(t)), ACUTE, 0.1)).toBe(true);
      }
    }
  });
});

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

describe('Penrose tilings', () => {
  it('preserves reference seam ordering, unmatched halves and filtered output', () => {
    const seam = (x: number, apexY: number, type: 0 | 1) => ({
      type, a: { x, y: apexY }, b: { x, y: 0 }, c: { x: x + 1, y: 0 },
    });
    const tris = [
      seam(0, 1, 0), seam(0, -1, 0),
      seam(3, 1, 0), seam(3, -1, 1),
      seam(6, 1, 0), seam(6, -1, 0), seam(6, 2, 0),
      seam(9, 1, 1), seam(30, 1, 0), seam(30, -1, 0),
    ];
    const bounds = { minX: -1, minY: -2, maxX: 12, maxY: 2 };
    const reference = mergeHalves(tris, 0.01).filter((tile) => boundsIntersect(bbox(tile.vertices), bounds));
    expect(mergeAndFilter(tris, 0.01, bounds)).toEqual(reference);
    expect(reference.some((tile) => tile.vertices.length === 4)).toBe(true);
    expect(reference.filter((tile) => tile.vertices.length === 3)).toHaveLength(6);
  });
  for (const variant of ['P3', 'P2'] as const) {
    it(`${variant} retains the reference merge order and metadata after filtering`, () => {
      for (const bounds of [
        { minX: -300, minY: -200, maxX: 300, maxY: 200 },
        { minX: 1000000, minY: -1000000, maxX: 1000400, maxY: -999700 },
      ]) {
        const params = { penroseType: variant, iterations: 4 };
        const { tris, edge } = generatePenroseHalves(bounds, 40, params, variant);
        const expected = mergeHalves(tris, edge / 100)
          .filter((tile) => boundsIntersect(bbox(tile.vertices), bounds));
        expect(penroseTiling.generate(bounds, 40, params)).toEqual(expected);
      }
    });
    it(`${variant} retains complete, edge-matched tiles across fixed-seed refinement levels`, () => {
      const bounds = { minX: -200, minY: -150, maxX: 200, maxY: 150 };
      const core = { minX: -190, minY: -140, maxX: 190, maxY: 140 };
      const workBounds = expandBounds(bounds, 4 * 1000 / PHI ** 7);
      const subdivide = variant === 'P3' ? subdivideP3 : subdivideP2;
      let pruned = initialWheel(1000, variant);
      let reference = pruned;
      for (let level = 1; level <= 8; level++) {
        pruned = subdivide(pruned).filter((tri) =>
          boundsIntersect(bbox(triVertices(tri)), workBounds));
        reference = subdivide(reference);
        if (level < 7) continue;
        const tilesInView = (tris: typeof pruned) =>
          mergeHalves(tris, 1000 / PHI ** level / 100)
            .filter((tile) => boundsIntersect(bbox(tile.vertices), bounds));
        const tiles = tilesInView(pruned);
        expect(tiles.map(tileKey).sort()).toEqual(tilesInView(reference).map(tileKey).sort());
        expect(tiles.every((tile) => tile.vertices.length === 4)).toBe(true);
        const edges = checkEdgeToEdge(tiles, core, 1e-4);
        expect(edges.interiorEdges).toBeGreaterThan(0);
        expect(edges.mismatched).toHaveLength(0);
        const coverage = checkCoverage(tiles, core, 1000);
        expect(coverage.sampled).toBeGreaterThan(900);
        expect(coverage.gaps).toHaveLength(0);
        expect(coverage.overlaps).toHaveLength(0);
      }
    });

    it(`${variant} covers the plane without gaps or overlaps`, () => {
      const tiles = penroseTiling.generate(BOUNDS, 40, {
        penroseType: variant,
        iterations: 4,
      });
      expect(tiles.length).toBeGreaterThan(50);
      const coverage = checkCoverage(tiles, CORE, 1500);
      expect(coverage.sampled).toBeGreaterThan(800);
      expect(
        coverage.gaps,
        `${variant} gaps e.g. ${JSON.stringify(coverage.gaps[0])}`
      ).toHaveLength(0);
      expect(
        coverage.overlaps,
        `${variant} overlaps e.g. ${JSON.stringify(coverage.overlaps[0])}`
      ).toHaveLength(0);
    });

    it(`${variant} retains the same tiles when the view changes or a larger wheel is needed`, () => {
      const params = { penroseType: variant, iterations: 4 };
      const boundsList: Bounds[] = [
        { minX: -1000, minY: -400, maxX: 1000, maxY: 400 },
        { minX: -1400, minY: -400, maxX: 1400, maxY: 400 },
        { minX: -3800, minY: -400, maxX: 3800, maxY: 400 },
        { minX: -990, minY: -400, maxX: 1010, maxY: 400 },
      ];
      const core = { minX: -900, minY: -300, maxX: 900, maxY: 300 };
      const keys = boundsList.map((bounds) =>
        interiorTiles(penroseTiling.generate(bounds, 55, params), core).map(tileKey).sort()
      );
      expect(keys[0].length).toBeGreaterThan(50);
      expect(keys[1]).toEqual(keys[0]);
      expect(keys[2]).toEqual(keys[0]);
      expect(keys[3]).toEqual(keys[0]);

      const options = {
        ...INITIAL_STATE,
        colorScheme: 'custom' as const,
        customPalette: { ...DEFAULT_PALETTE, mapping: 'tile' as const },
        motion: { ...DEFAULT_MOTION, colors: 'staggered' as const, colorPhase: 0.3 },
      };
      const colored = (bounds: Bounds) =>
        interiorTiles(penroseTiling.generate(bounds, 55, params), core)
          .map((tile) => `${tileKey(tile)}:${sceneTileColor(options, tile)}`).sort();
      expect(colored(boundsList[1])).toEqual(colored(boundsList[0]));
      expect(colored(boundsList[2])).toEqual(colored(boundsList[0]));

      for (const origin of [100000, 999999000, -1000000000]) {
        const far = { minX: origin, minY: origin, maxX: origin + 800, maxY: origin + 600 };
        const shifted = { ...far, minX: far.minX + 10, maxX: far.maxX + 10 };
        const farCore = { minX: origin + 100, minY: origin + 100, maxX: origin + 700, maxY: origin + 500 };
        const firstTiles = penroseTiling.generate(far, 55, params);
        const first = interiorTiles(firstTiles, farCore).map(tileKey).sort();
        const second = interiorTiles(penroseTiling.generate(shifted, 55, params), farCore).map(tileKey).sort();
        expect(first.length).toBeGreaterThan(20);
        expect(second).toEqual(first);
        expect(firstTiles.every((tile) => tile.vertices.length === 4)).toBe(true);
      }
    });

    it(`${variant} retains tile colors after buffer regeneration`, () => {
      const options = {
        ...INITIAL_STATE,
        colorScheme: 'custom' as const,
        customPalette: { ...DEFAULT_PALETTE, mapping: 'tile' as const },
        motion: { ...DEFAULT_MOTION, colors: 'staggered' as const, colorPhase: 0.3 },
        patternParams: { penroseType: variant, iterations: 4 },
      };
      const core = { minX: 610, minY: 0, maxX: 800, maxY: 600 };
      const colors = (panX: number) => generateScene(
        'penrose', { ...options, panX }, 800, 600, 600, 450
      ).filter(({ tile }) => interiorTiles([tile], core).length)
        .map(({ tile, color }) => `${tileKey(tile)}:${color}`)
        .sort();
      const original = colors(0);
      expect(original.length).toBeGreaterThan(10);
      expect(colors(-610)).toEqual(original);
      expect(colors(0)).toEqual(original);
    });

    it(`${variant} retains visible tiles and colors across zoom, rotation and resize`, () => {
      const options = {
        ...INITIAL_STATE,
        colorScheme: 'custom' as const,
        customPalette: { ...DEFAULT_PALETTE, mapping: 'tile' as const },
        patternParams: { penroseType: variant, iterations: 4 },
      };
      const core = { minX: 250, minY: 200, maxX: 450, maxY: 350 };
      const colors = (zoomLevel: number, rotation: number, width: number, height: number) =>
        generateScene('penrose', { ...options, zoomLevel, rotation }, width, height)
          .filter(({ tile }) => interiorTiles([tile], core).length)
          .map(({ tile, color }) => `${tileKey(tile)}:${color}`).sort();
      const original = colors(1, 0, 800, 600);
      expect(original.length).toBeGreaterThan(3);
      expect(colors(1.5, 0, 800, 600)).toEqual(original);
      expect(colors(1, 45, 800, 600)).toEqual(original);
      expect(colors(1, 0, 900, 700)).toEqual(original);
    });

    it(`${variant} preserves interior tiles across the former adaptive zoom boundary`, () => {
      const options = {
        ...INITIAL_STATE,
        patternParams: { penroseType: variant, iterations: 4 },
      };
      const core = { minX: 100, minY: 100, maxX: 700, maxY: 500 };
      const tilesAt = (zoomLevel: number) => generateScene(
        'penrose', { ...options, zoomLevel }, 800, 600,
      ).filter(({ tile }) => interiorTiles([tile], core).length)
        .map(({ tile }) => tileKey(tile)).sort();
      const before = tilesAt(0.2507);
      expect(before.length).toBeGreaterThan(50);
      expect(tilesAt(0.2508)).toEqual(before);
    });
  }

  it('P3 merges halves into rhombi (thin 36/144, thick 72/108)', () => {
    const { tris, edge } = generatePenroseHalves(BOUNDS, 40, { iterations: 4 }, 'P3');
    const tiles = interiorTiles(mergeHalves(tris, edge / 100), BOUNDS);
    const quads = tiles.filter((t) => t.vertices.length === 4);
    expect(quads.length / tiles.length).toBeGreaterThan(0.95);
    for (const q of quads.slice(0, 500)) {
      const angles = polygonAngles(q.vertices);
      const thin = anglesMatch(angles, [36, 36, 144, 144], 0.1);
      const thick = anglesMatch(angles, [72, 72, 108, 108], 0.1);
      expect(thin || thick, `angles ${angles.map((a) => a.toFixed(1))}`).toBe(true);
    }
  });

  it('P2 merges halves into kites and darts', () => {
    const { tris, edge } = generatePenroseHalves(BOUNDS, 40, { iterations: 4, penroseType: 'P2' }, 'P2');
    const tiles = interiorTiles(mergeHalves(tris, edge / 100), BOUNDS);
    const quads = tiles.filter((t) => t.vertices.length === 4);
    expect(quads.length / tiles.length).toBeGreaterThan(0.95);
    for (const q of quads.slice(0, 500)) {
      const angles = polygonAngles(q.vertices);
      // acos reports the reflex dart vertex (216°) as 144°.
      const kite = anglesMatch(angles, [72, 72, 72, 144], 0.1);
      const dart = anglesMatch(angles, [36, 36, 72, 144], 0.1);
      expect(kite || dart, `angles ${angles.map((a) => a.toFixed(1))}`).toBe(true);
    }
  });

  it('respects the detail level parameter', () => {
    const coarse = penroseTiling.generate(BOUNDS, 40, { iterations: 2 });
    const fine = penroseTiling.generate(BOUNDS, 40, { iterations: 6 });
    expect(fine.length).toBeGreaterThan(coarse.length * 2);
  });
});
