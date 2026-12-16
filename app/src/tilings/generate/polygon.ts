export interface Point {
  x: number;
  y: number;
}

export interface Tile {
  vertices: Point[];
  center: Point;
  color?: string;
  /**
   * Optional shape-class index set by generators (e.g. thick vs thin Penrose
   * rhombi). Used by color schemes to give each shape class a stable color.
   */
  colorIndex?: number;
}

/** Axis-aligned world-space rectangle that generated tiles must cover. */
export interface Bounds {
  minX: number;
  minY: number;
  maxX: number;
  maxY: number;
}

export function expandBounds(b: Bounds, margin: number): Bounds {
  return {
    minX: b.minX - margin,
    minY: b.minY - margin,
    maxX: b.maxX + margin,
    maxY: b.maxY + margin,
  };
}

/** Bounding box of a set of points. */
export function bbox(points: Point[]): Bounds {
  let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
  for (const p of points) {
    if (p.x < minX) minX = p.x;
    if (p.y < minY) minY = p.y;
    if (p.x > maxX) maxX = p.x;
    if (p.y > maxY) maxY = p.y;
  }
  return { minX, minY, maxX, maxY };
}

export function boundsIntersect(a: Bounds, b: Bounds): boolean {
  return !(a.maxX < b.minX || a.minX > b.maxX || a.maxY < b.minY || a.minY > b.maxY);
}

/** Signed polygon area (positive for counter-clockwise in math coords). */
export function signedArea(vertices: Point[]): number {
  let area = 0;
  const origin = vertices[0];
  for (let i = 0; i < vertices.length; i++) {
    const a = vertices[i];
    const b = vertices[(i + 1) % vertices.length];
    area += (a.x - origin.x) * (b.y - origin.y) - (b.x - origin.x) * (a.y - origin.y);
  }
  return area / 2;
}

export function polygonArea(vertices: Point[]): number {
  return Math.abs(signedArea(vertices));
}

function cross(a: Point, b: Point, c: Point): number {
  return (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x);
}

export function triangulatePolygon(points: Point[]): [Point, Point, Point][] {
  if (points.length < 3) return [];
  if (points.length === 3) return [[points[0], points[1], points[2]]];
  const area = signedArea(points);
  if (Math.abs(area) < 1e-8) return [];
  const orientation = Math.sign(area);
  const remaining = points.map((_, index) => index);
  const triangles: [Point, Point, Point][] = [];
  while (remaining.length > 3) {
    let clipped = false;
    for (let i = 0; i < remaining.length; i++) {
      const previous = remaining[(i + remaining.length - 1) % remaining.length];
      const current = remaining[i];
      const next = remaining[(i + 1) % remaining.length];
      const a = points[previous], b = points[current], c = points[next];
      if (orientation * cross(a, b, c) <= 1e-8) continue;
      const containsPoint = remaining.some((index) =>
        index !== previous && index !== current && index !== next &&
        orientation * cross(a, b, points[index]) >= 0 &&
        orientation * cross(b, c, points[index]) >= 0 &&
        orientation * cross(c, a, points[index]) >= 0);
      if (containsPoint) continue;
      triangles.push([a, b, c]);
      remaining.splice(i, 1);
      clipped = true;
      break;
    }
    if (!clipped) throw new Error('Unable to triangulate a non-convex tile.');
  }
  triangles.push([points[remaining[0]], points[remaining[1]], points[remaining[2]]]);
  return triangles;
}

export function centroid(vertices: Point[]): Point {
  let x = 0, y = 0;
  for (const v of vertices) {
    x += v.x;
    y += v.y;
  }
  return { x: x / vertices.length, y: y / vertices.length };
}

/** Build a tile from vertices, computing its centroid as the center. */
export function makeTile(vertices: Point[], colorIndex?: number): Tile {
  const tile: Tile = { vertices, center: centroid(vertices) };
  if (colorIndex !== undefined) tile.colorIndex = colorIndex;
  return tile;
}

/** Point-in-polygon test (ray casting). */
export function pointInPolygon(p: Point, vertices: Point[]): boolean {
  let inside = false;
  for (let i = 0, j = vertices.length - 1; i < vertices.length; j = i++) {
    const vi = vertices[i];
    const vj = vertices[j];
    if (
      vi.y > p.y !== vj.y > p.y &&
      p.x < ((vj.x - vi.x) * (p.y - vi.y)) / (vj.y - vi.y) + vi.x
    ) {
      inside = !inside;
    }
  }
  return inside;
}
