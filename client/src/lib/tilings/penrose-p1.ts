import { Point, Tile } from '@/types/tiling';
import { Bounds, bbox, boundsIntersect, makeTile } from './geometry';
import { adaptiveTileSize, PENROSE_TILE_BUDGET } from './detail';

/**
 * Penrose P1 (pentagon / star / boat / diamond) tiling via the Tilings
 * Encyclopedia φ² substitution with protruding children and deduplication.
 *
 * Exact rule geometry (unit-edge children, parent edge φ²):
 *  - pentagon → inverted central pentagon + 5 petals (flower) + 5 diamond
 *    candidates in the notches (deduped/collision-filtered across parents);
 *  - star → central star rotated 36° + 5 pocket pentagons at φR along the
 *    tip rays + 5 outward boats whose star-centers sit at φ²R, decks flush
 *    against the pocket pentagons and middle tips landing on the parent tips;
 *  - boat → the star rule restricted to its 3 tip rays;
 *  - diamond → pentagon/star/boat chain anchored so the star's outer tip and
 *    the boat's middle tip land exactly on the parent diamond's tips.
 *
 * Verified by Monte-Carlo coverage tests: multi-level expansions have zero
 * gaps and zero overlaps from both star and pentagon seeds.
 */

const PHI = (1 + Math.sqrt(5)) / 2;
const LAMBDA = PHI * PHI; // inflation factor
const R1 = 1 / (2 * Math.sin(Math.PI / 5)); // pentagon circumradius ~0.85065
const SR_OUT = PHI * R1; // star tip radius ~1.37638
const SR_IN = R1 / PHI; // star notch radius ~0.52573
const D_PENT = SR_IN + R1; // pocket pentagon center ~1.37638
const D_BOAT = LAMBDA * R1; // outer boat star-center ~2.22703
const D_DIAM = R1 + Math.cos(Math.PI / 10); // notch diamond center ~1.80170
const DIAM_TIP = LAMBDA * Math.cos(Math.PI / 10); // parent diamond tip ~2.49007

type P1Type = 'pent' | 'star' | 'boat' | 'diamond';

interface P1Tile {
  type: P1Type;
  c: Point;
  rot: number; // degrees
  s: number; // edge length
  candidate?: boolean;
}

const deg2rad = (d: number) => (d * Math.PI) / 180;
const cis = (deg: number): Point => ({
  x: Math.cos(deg2rad(deg)),
  y: Math.sin(deg2rad(deg)),
});
const add = (p: Point, q: Point): Point => ({ x: p.x + q.x, y: p.y + q.y });
const mul = (p: Point, s: number): Point => ({ x: p.x * s, y: p.y * s });
const rotp = (p: Point, deg: number): Point => {
  const c = Math.cos(deg2rad(deg));
  const s = Math.sin(deg2rad(deg));
  return { x: p.x * c - p.y * s, y: p.x * s + p.y * c };
};

export function p1Outline(t: P1Tile): Point[] {
  const { type, c, rot, s } = t;
  if (type === 'pent') {
    const v: Point[] = [];
    for (let k = 0; k < 5; k++) v.push(add(c, mul(cis(rot + 72 * k), R1 * s)));
    return v;
  }
  if (type === 'star') {
    const v: Point[] = [];
    for (let k = 0; k < 5; k++) {
      v.push(add(c, mul(cis(rot + 72 * k), SR_OUT * s)));
      v.push(add(c, mul(cis(rot + 36 + 72 * k), SR_IN * s)));
    }
    return v;
  }
  if (type === 'boat') {
    // c is the underlying 5-fold star center; rot = middle tip direction.
    return [
      add(c, mul(cis(rot - 72), SR_OUT * s)),
      add(c, mul(cis(rot - 36), SR_IN * s)),
      add(c, mul(cis(rot), SR_OUT * s)),
      add(c, mul(cis(rot + 36), SR_IN * s)),
      add(c, mul(cis(rot + 72), SR_OUT * s)),
      add(c, mul(cis(rot + 108), SR_IN * s)),
      add(c, mul(cis(rot - 108), SR_IN * s)),
    ];
  }
  const lo = Math.cos(Math.PI / 10) * s;
  const sh = Math.sin(Math.PI / 10) * s;
  return [
    add(c, mul(cis(rot), lo)),
    add(c, mul(cis(rot + 90), sh)),
    add(c, mul(cis(rot + 180), lo)),
    add(c, mul(cis(rot + 270), sh)),
  ];
}

/** Children in the local frame: parent rot = 90, parent edge λ, children edge 1. */
function localChildren(type: P1Type): P1Tile[] {
  const out: P1Tile[] = [];
  if (type === 'pent') {
    out.push({ type: 'pent', c: { x: 0, y: 0 }, rot: 126, s: 1 });
    for (let k = 0; k < 5; k++) {
      const t = 90 + 72 * k;
      const nu = 126 + 72 * k;
      out.push({ type: 'pent', c: mul(cis(t), D_PENT), rot: t, s: 1 });
      out.push({
        type: 'diamond',
        c: mul(cis(nu), D_DIAM),
        rot: nu,
        s: 1,
        candidate: true,
      });
    }
  } else if (type === 'star' || type === 'boat') {
    out.push({ type: 'star', c: { x: 0, y: 0 }, rot: 126, s: 1 });
    const ks = type === 'star' ? [0, 1, 2, 3, 4] : [-1, 0, 1];
    for (const k of ks) {
      const t = 90 + 72 * k;
      out.push({ type: 'pent', c: mul(cis(t), D_PENT), rot: t + 180, s: 1 });
      out.push({ type: 'boat', c: mul(cis(t), D_BOAT), rot: t, s: 1 });
    }
  } else {
    // Diamond: star/pent/boat chain along the +rot axis.
    const anchor = DIAM_TIP - SR_OUT; // 1.11369
    out.push({ type: 'pent', c: mul(cis(90), anchor - D_PENT), rot: 90, s: 1 });
    out.push({ type: 'star', c: mul(cis(90), anchor), rot: 90, s: 1 });
    out.push({ type: 'boat', c: mul(cis(90), -anchor), rot: 270, s: 1 });
  }
  return out;
}

function pointInPoly(p: Point, v: Point[]): boolean {
  let inside = false;
  for (let i = 0, j = v.length - 1; i < v.length; j = i++) {
    if (
      v[i].y > p.y !== v[j].y > p.y &&
      p.x < ((v[j].x - v[i].x) * (p.y - v[i].y)) / (v[j].y - v[i].y) + v[i].x
    ) {
      inside = !inside;
    }
  }
  return inside;
}

function dedupAndFilter(tiles: P1Tile[]): P1Tile[] {
  if (tiles.length === 0) return tiles;
  const eps = tiles[0].s * 0.01;
  const seen = new Map<string, P1Tile>();
  const result: P1Tile[] = [];
  for (const t of tiles) {
    const m = t.type === 'pent' || t.type === 'star' ? 72 : 360;
    const rot = ((t.rot % m) + m) % m;
    let key: string;
    if (t.type === 'diamond') {
      // The same diamond can be emitted from both sides with opposite rot.
      const rot180 = rot % 180;
      key = `d|${Math.round(t.c.x / eps)},${Math.round(t.c.y / eps)}|${Math.round(rot180 / 0.5)}`;
    } else {
      key = `${t.type}|${Math.round(t.c.x / eps)},${Math.round(t.c.y / eps)}|${Math.round(rot / 0.5)}`;
    }
    const prev = seen.get(key);
    if (prev) {
      prev.candidate = prev.candidate && t.candidate;
      continue;
    }
    const copy = { ...t, rot };
    seen.set(key, copy);
    result.push(copy);
  }
  // Drop diamond candidates whose center lies inside any firm tile (those
  // notches are occupied by protruding boats/stars of neighboring supertiles).
  const firm = result.filter((t) => !(t.type === 'diamond' && t.candidate));
  const polys = firm.map((t) => {
    const v = p1Outline(t);
    return { v, box: bbox(v) };
  });
  const kept: P1Tile[] = [];
  for (const t of result) {
    if (!(t.type === 'diamond' && t.candidate)) {
      kept.push(t);
      continue;
    }
    let collides = false;
    for (const { v, box } of polys) {
      if (
        t.c.x < box.minX || t.c.x > box.maxX ||
        t.c.y < box.minY || t.c.y > box.maxY
      ) {
        continue;
      }
      if (pointInPoly(t.c, v)) {
        collides = true;
        break;
      }
    }
    if (!collides) kept.push(t);
  }
  return kept;
}

function expandOnce(tiles: P1Tile[], bounds: Bounds): P1Tile[] {
  const out: P1Tile[] = [];
  for (const t of tiles) {
    const s = t.s / LAMBDA;
    for (const ch of localChildren(t.type)) {
      const child: P1Tile = {
        type: ch.type,
        c: add(t.c, mul(rotp(ch.c, t.rot - 90), s)),
        rot: ch.rot + t.rot - 90,
        s,
        candidate: ch.candidate,
      };
      // Prune children that cannot affect the bounds (allowing for the
      // protrusion reach of later expansions, ~2 edge lengths).
      const reach = s * 4;
      if (
        child.c.x > bounds.minX - reach && child.c.x < bounds.maxX + reach &&
        child.c.y > bounds.minY - reach && child.c.y < bounds.maxY + reach
      ) {
        out.push(child);
      }
    }
  }
  return dedupAndFilter(out);
}

const TYPE_COLOR: Record<P1Type, number> = { pent: 0, star: 1, boat: 2, diamond: 3 };

export function p1SeedSteps(bounds: Bounds, edge: number): number {
  const radius = Math.max(
    Math.hypot(bounds.minX, bounds.minY), Math.hypot(bounds.maxX, bounds.minY),
    Math.hypot(bounds.minX, bounds.maxY), Math.hypot(bounds.maxX, bounds.maxY),
  );
  return Math.max(1, Math.ceil(Math.log(2.2 * radius / edge) / Math.log(LAMBDA)));
}

export function generateP1(
  bounds: Bounds,
  tileSize: number,
  detail: number,
  detailArea?: number,
): Tile[] {
  // Target edge length, shifted by the detail slider (one slider step = φ).
  let edge = tileSize * Math.pow(PHI, 4 - Math.round(detail));
  const area = detailArea ?? (bounds.maxX - bounds.minX) * (bounds.maxY - bounds.minY);
  const minEdge = Math.sqrt(area / PENROSE_TILE_BUDGET);
  edge = adaptiveTileSize(edge, minEdge);

  // The seed star's own interior is guaranteed covered; its inscribed
  // disk has radius ~0.5·s.
  const steps = p1SeedSteps(bounds, edge);
  const seedScale = edge * Math.pow(LAMBDA, steps);

  let tiles: P1Tile[] = [
    { type: 'star', c: { x: 0, y: 0 }, rot: 90, s: seedScale },
  ];
  for (let i = 0; i < steps; i++) {
    tiles = expandOnce(tiles, bounds);
  }

  const result: Tile[] = [];
  for (const t of tiles) {
    const v = p1Outline(t);
    if (boundsIntersect(bbox(v), bounds)) {
      result.push(makeTile(v, TYPE_COLOR[t.type]));
    }
  }
  return result;
}
