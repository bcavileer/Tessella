import { Point, Tile } from '@/types/tiling';
import { Bounds, polygonArea } from '../geometry';
import { expect } from 'vitest';
import { analyzeDeterministicGeometry } from '../inspection';
export { checkCoverage, checkEdgeToEdge, mulberry32 } from '../inspection';

export function expectDiskGeometry(tiles: Tile[], core: Bounds, tolerance = 1e-6): void {
  const result = analyzeDeterministicGeometry(tiles, core, tolerance);
  expect(result).toMatchObject({
    connectedComponents: 1, eulerCharacteristic: 1, holes: 0,
    orientedEdgeMismatchCount: 0, tJunctionCount: 0, vertexClusteringReliable: true,
  });
  expect(Math.abs(result.areaResidual)).toBeLessThan(
    tolerance * ((core.maxX - core.minX) + (core.maxY - core.minY)),
  );
}

/** Sum of tile areas clipped roughly to tiles intersecting the core. */
export function totalArea(tiles: Tile[]): number {
  return tiles.reduce((sum, t) => sum + polygonArea(t.vertices), 0);
}

/** Interior angles of a polygon in degrees, sorted ascending. */
export function polygonAngles(vertices: Point[]): number[] {
  const n = vertices.length;
  const angles: number[] = [];
  for (let i = 0; i < n; i++) {
    const prev = vertices[(i + n - 1) % n];
    const cur = vertices[i];
    const next = vertices[(i + 1) % n];
    const v1 = { x: prev.x - cur.x, y: prev.y - cur.y };
    const v2 = { x: next.x - cur.x, y: next.y - cur.y };
    const dot = v1.x * v2.x + v1.y * v2.y;
    const mag = Math.hypot(v1.x, v1.y) * Math.hypot(v2.x, v2.y);
    angles.push((Math.acos(Math.max(-1, Math.min(1, dot / mag))) * 180) / Math.PI);
  }
  return angles.sort((a, b) => a - b);
}

/** True if the sorted angle lists match within tolerance. */
export function anglesMatch(
  actual: number[],
  expected: number[],
  tolerance = 0.01
): boolean {
  if (actual.length !== expected.length) return false;
  return actual.every((a, i) => Math.abs(a - expected[i]) < tolerance);
}
