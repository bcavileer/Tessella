// Model for the diagonal rearrangement. The start and end positions of the four
// triangles come from the Lean-generated table; in between, each triangle moves
// rigidly (a rotation about its centre plus a slide) so it keeps its shape.
import { DIAGONAL } from '../number-line-data';
import type { GridTriangle } from '../number-line-data';

export type Vertex = readonly [number, number];

function centroid(triangle: readonly Vertex[]): Vertex {
  return [
    (triangle[0][0] + triangle[1][0] + triangle[2][0]) / 3,
    (triangle[0][1] + triangle[1][1] + triangle[2][1]) / 3,
  ];
}

function edgeAngle(triangle: readonly Vertex[]): number {
  return Math.atan2(triangle[1][1] - triangle[0][1], triangle[1][0] - triangle[0][0]);
}

/** The shortest signed turn from the start orientation to the end orientation. */
function turn(start: GridTriangle, end: GridTriangle): number {
  const raw = edgeAngle(end) - edgeAngle(start);
  return Math.atan2(Math.sin(raw), Math.cos(raw));
}

export function placeTriangle(start: GridTriangle, end: GridTriangle, t: number): Vertex[] {
  if (t <= 0) return start.map(([x, y]) => [x, y] as const);
  if (t >= 1) return end.map(([x, y]) => [x, y] as const);
  const [sx, sy] = centroid(start);
  const [ex, ey] = centroid(end);
  const angle = turn(start, end) * t;
  const cos = Math.cos(angle);
  const sin = Math.sin(angle);
  const cx = sx + (ex - sx) * t;
  const cy = sy + (ey - sy) * t;
  return start.map(([x, y]) => {
    const dx = x - sx;
    const dy = y - sy;
    return [cx + dx * cos - dy * sin, cy + dx * sin + dy * cos] as const;
  });
}

export function arrangement(t: number): Vertex[][] {
  return DIAGONAL.initial.map((start, index) => placeTriangle(start, DIAGONAL.final[index], t));
}

export const DIAGONAL_SQUARE: readonly Vertex[] = DIAGONAL.square;

/** Snap a released slider to whichever arrangement is nearer. */
export function settle(t: number): 0 | 1 {
  return t < 0.5 ? 0 : 1;
}
