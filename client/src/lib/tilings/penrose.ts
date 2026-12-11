import { PatternParameters, Point, Tile } from '@/types/tiling';
import { Bounds, bbox, boundsIntersect, expandBounds, makeTile } from './geometry';
import { TilingEntry } from './types';
import { generateP1 } from './penrose-p1';

const PHI = (1 + Math.sqrt(5)) / 2;

/**
 * Robinson-triangle substitution engine for Penrose P2 (kite & dart) and
 * P3 (rhombi). Tiles are built from "half tiles":
 *
 *  - acute golden triangle (angles 36-72-72): half of a thin rhombus (P3)
 *    or half of a kite (P2)
 *  - golden gnomon (angles 36-36-108): half of a thick rhombus (P3)
 *    or half of a dart (P2)
 *
 * Triangles are stored as (a, b, c) such that the "seam" — the internal edge
 * along which a half tile joins its mirror twin to form the full rhombus,
 * kite or dart — is always the b–c edge. (For P3 the apex is `a`; for P2 the
 * apex is `b`.) This uniform seam convention was verified by exhaustive
 * search: interior halves pair at 100%.
 */
export interface Tri {
  /** 0 = acute (thin half / kite half), 1 = gnomon (thick half / dart half) */
  type: 0 | 1;
  a: Point;
  b: Point;
  c: Point;
}

function lerpP(p: Point, q: Point, t: number): Point {
  return { x: p.x + (q.x - p.x) * t, y: p.y + (q.y - p.y) * t };
}

/** One deflation step for P3 (preshing.com subdivision rules). */
export function subdivideP3(tris: Tri[]): Tri[] {
  const out: Tri[] = [];
  const inv = 1 / PHI;
  for (const { type, a, b, c } of tris) {
    if (type === 0) {
      const p = lerpP(a, b, inv);
      out.push({ type: 0, a: c, b: p, c: b });
      out.push({ type: 1, a: p, b: c, c: a });
    } else {
      const q = lerpP(b, a, inv);
      const r = lerpP(b, c, inv);
      out.push({ type: 1, a: r, b: c, c: a });
      out.push({ type: 1, a: q, b: r, c: b });
      out.push({ type: 0, a: r, b: q, c: a });
    }
  }
  return out;
}

/**
 * One deflation step for P2 (standard kite/dart half-tile rules; the apex of
 * each half tile is its 2nd vertex). Children are ordered so the b–c edge is
 * always the kite/dart seam.
 */
export function subdivideP2(tris: Tri[]): Tri[] {
  const out: Tri[] = [];
  const inv = 1 / PHI;
  for (const { type, a, b, c } of tris) {
    if (type === 0) {
      // half-kite (a, b=apex, c)
      const q = lerpP(a, b, inv);
      const r = lerpP(b, c, inv);
      out.push({ type: 1, a: r, b: q, c: b });
      out.push({ type: 0, a: q, b: a, c: r });
      out.push({ type: 0, a: c, b: a, c: r });
    } else {
      // half-dart (a, b=apex, c)
      const p = lerpP(c, a, inv);
      out.push({ type: 1, a: b, b: p, c: a });
      out.push({ type: 0, a: p, b: c, c: b });
    }
  }
  return out;
}

function triBBox(t: Tri) {
  return bbox([t.a, t.b, t.c]);
}

function keyOf(p: Point, epsilon: number): string {
  return `${Math.round(p.x / epsilon)},${Math.round(p.y / epsilon)}`;
}

/**
 * Merge mirror-twin half tiles into full tiles (rhombi for P3, kites/darts
 * for P2) so rendered grid lines show real tile boundaries. The seam is the
 * b–c edge in both variants. Unpaired halves (at the pruned patch boundary)
 * are emitted as triangles.
 */
export function mergeHalves(tris: Tri[], epsilon: number): Tile[] {
  const bySeam = new Map<string, number[]>();
  for (let i = 0; i < tris.length; i++) {
    const t = tris[i];
    const k1 = keyOf(t.b, epsilon);
    const k2 = keyOf(t.c, epsilon);
    const key = k1 < k2 ? `${k1}|${k2}` : `${k2}|${k1}`;
    const list = bySeam.get(key);
    if (list) list.push(i);
    else bySeam.set(key, [i]);
  }

  const tiles: Tile[] = [];
  const used = new Set<number>();
  bySeam.forEach((indices) => {
    if (indices.length === 2) {
      const t1 = tris[indices[0]];
      const t2 = tris[indices[1]];
      if (t1.type === t2.type) {
        used.add(indices[0]).add(indices[1]);
        // Quad: third1, seam-b, third2, seam-c
        tiles.push(makeTile([t1.a, t1.b, t2.a, t1.c], t1.type));
      }
    }
  });
  for (let i = 0; i < tris.length; i++) {
    if (!used.has(i)) {
      const t = tris[i];
      tiles.push(makeTile([t.a, t.b, t.c], t.type));
    }
  }
  return tiles;
}

/** Initial wheel of 10 acute half tiles around the origin. */
export function initialWheel(radius: number, variant: 'P2' | 'P3', rotation = 0): Tri[] {
  const tris: Tri[] = [];
  if (variant === 'P3') {
    // Decagon wheel of thin-rhombus halves (apex at origin, base outward).
    for (let i = 0; i < 10; i++) {
      let b: Point = {
        x: radius * Math.cos(((2 * i - 1) * Math.PI) / 10 + rotation),
        y: radius * Math.sin(((2 * i - 1) * Math.PI) / 10 + rotation),
      };
      let c: Point = {
        x: radius * Math.cos(((2 * i + 1) * Math.PI) / 10 + rotation),
        y: radius * Math.sin(((2 * i + 1) * Math.PI) / 10 + rotation),
      };
      if (i % 2 === 0) [b, c] = [c, b];
      tris.push({ type: 0, a: { x: 0, y: 0 }, b, c });
    }
  } else {
    // "Sun": five kites with their 72° corners meeting at the origin.
    // P2 half tiles carry the apex as the 2nd vertex.
    for (let k = 0; k < 5; k++) {
      const axis = (2 * Math.PI * k) / 5 + rotation;
      const b: Point = {
        x: radius * Math.cos(axis),
        y: radius * Math.sin(axis),
      };
      for (const sign of [-1, 1]) {
        const angle = axis + (sign * Math.PI) / 5;
        const c: Point = {
          x: radius * Math.cos(angle),
          y: radius * Math.sin(angle),
        };
        tris.push({ type: 0, a: b, b: { x: 0, y: 0 }, c });
      }
    }
  }
  return tris;
}

function subdivideAndPrune(tris: Tri[], bounds: Bounds, variant: 'P2' | 'P3'): Tri[] {
  const subdivide = variant === 'P3' ? subdivideP3 : subdivideP2;
  const result: Tri[] = [];
  for (const tri of tris) {
    for (const child of subdivide([tri])) {
      if (boundsIntersect(triBBox(child), bounds)) result.push(child);
    }
  }
  return result;
}

export function mergeAndFilter(tris: Tri[], epsilon: number, bounds: Bounds): Tile[] {
  const bySeam = new Map<string, number | [number, number]>();
  const used = new Uint8Array(tris.length);
  for (let i = 0; i < tris.length; i++) {
    const t = tris[i];
    const k1 = keyOf(t.b, epsilon);
    const k2 = keyOf(t.c, epsilon);
    const key = k1 < k2 ? `${k1}|${k2}` : `${k2}|${k1}`;
    const previous = bySeam.get(key);
    if (previous === undefined) bySeam.set(key, i);
    else if (typeof previous === 'number' && previous >= 0) bySeam.set(key, [previous, i]);
    else bySeam.set(key, -1);
  }
  const tiles: Tile[] = [];
  bySeam.forEach((pair) => {
    if (!Array.isArray(pair)) return;
    const first = tris[pair[0]];
    const second = tris[pair[1]];
    if (first.type !== second.type) return;
    used[pair[0]] = 1;
    used[pair[1]] = 1;
    const vertices = [first.a, first.b, second.a, first.c];
    if (boundsIntersect(bbox(vertices), bounds)) tiles.push(makeTile(vertices, first.type));
  });
  for (let i = 0; i < tris.length; i++) {
    if (used[i]) continue;
    const t = tris[i];
    const vertices = [t.a, t.b, t.c];
    if (boundsIntersect(bbox(vertices), bounds)) tiles.push(makeTile(vertices, t.type));
  }
  return tiles;
}

export function generatePenroseHalves(
  bounds: Bounds,
  tileSize: number,
  params: PatternParameters,
  variant: 'P2' | 'P3',
  seedBounds?: Bounds,
): { tris: Tri[]; edge: number } {
  const plan = planPenroseSubdivision(bounds, tileSize, params, variant, seedBounds);
  let tris = plan.initial;
  for (let i = 0; i < plan.steps; i++) {
    tris = subdivideAndPrune(tris, plan.paddedBounds, variant);
  }
  return { tris, edge: plan.edge };
}

export interface PenroseSubdivisionPlan {
  initial: Tri[];
  steps: number;
  edge: number;
  radius: number;
  paddedBounds: Bounds;
  rotation: number;
}

export function planPenroseSubdivision(
  bounds: Bounds,
  tileSize: number,
  params: PatternParameters,
  variant: 'P2' | 'P3',
  seedBounds?: Bounds,
): PenroseSubdivisionPlan {
  const detail = Math.round(params.iterations ?? 4);
  // Detail slider shifts the target edge length relative to tileSize.
  const edge = tileSize * Math.pow(PHI, 4 - detail);

  // Retain both halves of tiles crossing the requested bounds.
  const paddedBounds = expandBounds(bounds, 3 * edge);
  // Wheels two levels apart nest after a 36° rotation. Fix the final scale
  // and alternate their orientation so larger wheels extend the same patch.
  const seed = seedBounds ? expandBounds(seedBounds, 3 * edge) : paddedBounds;
  const coverRadius = Math.max(
    Math.hypot(paddedBounds.minX, paddedBounds.minY),
    Math.hypot(paddedBounds.maxX, paddedBounds.minY),
    Math.hypot(paddedBounds.minX, paddedBounds.maxY),
    Math.hypot(paddedBounds.maxX, paddedBounds.maxY),
    Math.hypot(seed.minX, seed.minY),
    Math.hypot(seed.maxX, seed.minY),
    Math.hypot(seed.minX, seed.maxY),
    Math.hypot(seed.maxX, seed.maxY)
  );
  let steps = Math.max(
    1,
    Math.ceil(Math.log(coverRadius / (0.9 * edge)) / Math.log(PHI))
  );
  if (steps % 2 === 0) steps++;
  const radius = edge * Math.pow(PHI, steps);
  const rotation = steps % 4 === 1 ? Math.PI / 5 : 0;

  return {
    initial: initialWheel(radius, variant, rotation),
    steps,
    edge,
    radius,
    paddedBounds,
    rotation,
  };
}

export function generatePenrose(
  bounds: Bounds,
  tileSize: number,
  params: PatternParameters,
  detailArea?: number,
  seedBounds?: Bounds,
): Tile[] {
  if (params.penroseType === 'P1') {
    return generateP1(bounds, tileSize, params.iterations ?? 4, detailArea);
  }
  const variant = params.penroseType === 'P2' ? 'P2' : 'P3';
  const { tris, edge } = generatePenroseHalves(bounds, tileSize, params, variant, seedBounds);
  return mergeAndFilter(tris, edge / 100, bounds);
}

export const penroseTiling: TilingEntry = {
  id: 'penrose',
  name: 'Penrose Tiling',
  notation: 'Aperiodic',
  category: 'Non-Periodic',
  periodic: false,
  symmetryGroup: '5-fold',
  description:
    'A non-periodic tiling with five-fold symmetry, generated by golden-ratio substitution. P2 uses kites and darts; P3 uses thin and thick rhombi.',
  controls: [
    {
      kind: 'select',
      key: 'penroseType',
      label: 'Penrose Type',
      options: [
        { value: 'P3', label: 'P3 (Rhombi)' },
        { value: 'P2', label: 'P2 (Kite & Dart)' },
        { value: 'P1', label: 'P1 (Pentagons)' },
      ],
      defaultValue: 'P3',
    },
    {
      kind: 'slider',
      key: 'iterations',
      label: 'Detail Level',
      min: 1,
      max: 7,
      step: 1,
      defaultValue: 4,
      format: (v) => `${v} (higher = finer tiles)`,
    },
  ],
  generate: (bounds, tileSize, params, detailBounds) => generatePenrose(
    bounds, tileSize, params, detailBounds
      ? (detailBounds.maxX - detailBounds.minX) * (detailBounds.maxY - detailBounds.minY)
      : undefined,
    detailBounds,
  ),
};
