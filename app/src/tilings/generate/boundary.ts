import { PatternParameters, TilingType } from './types';
import { Point, Tile } from './polygon';
import { Bounds, makeTile } from './polygon';

export type GeneratorBackendId = 'native';

export interface P1GeneratorRequest {
  tiling: 'penrose-p1';
  bounds: Bounds;
  tileSize: number;
  detail: number;
  detailArea?: number;
}

export interface P2GeneratorRequest {
  tiling: 'penrose-p2';
  bounds: Bounds;
  seedBounds?: Bounds;
  tileSize: number;
  detail: number;
}

export interface P3GeneratorRequest {
  tiling: 'penrose-p3';
  bounds: Bounds;
  seedBounds?: Bounds;
  tileSize: number;
  detail: number;
}

export interface AmmannBeenkerGeneratorRequest {
  tiling: 'ammann-beenker';
  bounds: Bounds;
  detailBounds?: Bounds;
  tileSize: number;
  params?: PatternParameters;
}

export type PeriodicTiling = Exclude<TilingType, 'penrose' | 'ammann-beenker'>;

export interface PeriodicGeneratorRequest {
  tiling: PeriodicTiling;
  bounds: Bounds;
  tileSize: number;
  params?: PatternParameters;
}

export type GeneratorRequest =
  P1GeneratorRequest | P2GeneratorRequest | P3GeneratorRequest |
  AmmannBeenkerGeneratorRequest | PeriodicGeneratorRequest;

export const GENERATOR_BOUNDARY_CONTRACT = `Generate periodic, Ammann-Beenker or Penrose P1/P2/P3 tiles as one flat Float64 buffer.
For each tile emit [kind, vertexCount, x0, y0, ..., xN, yN]. Coordinates use
finite world-space units. P1 kinds 0–3 are pentagon, star, boat, and diamond.
P2 kind 0 is a kite half/full kite and kind 1 is a
dart half/full dart; paired quads use cyclic vertex order [a1, seam-b,
a2, seam-c], while an unmatched boundary half appears as the triangle
[a, b, c]. Periodic kinds follow each tiling's shape colors; rhombitrihexagonal
uses kind 0=hexagon, 1=square, 2=triangle; truncated-trihexagonal uses
kind 0=hexagon, 1=square, 2=dodecagon. The viewport box is
the final intersection target; subdivision may use a padded planning box.`;

export interface ActiveGeneratorBackend {
  id: GeneratorBackendId;
}

/** Backend used by the tiling registry entries. */
export const REGISTRY_GENERATOR_BACKEND: ActiveGeneratorBackend = { id: 'native' };

export function finiteKind(kind: unknown, request: GeneratorRequest): kind is number {
  return Number.isInteger(kind) &&
    (request.tiling === 'penrose-p1'
      ? kind === 0 || kind === 1 || kind === 2 || kind === 3
      : request.tiling === 'penrose-p2' || request.tiling === 'penrose-p3' ||
      request.tiling === 'ammann-beenker'
      ? kind === 0 || kind === 1
      : kind === 0 || kind === 1 || kind === 2);
}

function validTileShape(request: GeneratorRequest, kind: number, vertices: number): boolean {
  switch (request.tiling) {
    case 'penrose-p1': return (kind === 0 && vertices === 5) ||
      (kind === 1 && vertices === 10) || (kind === 2 && vertices === 7) ||
      (kind === 3 && vertices === 4);
    case 'penrose-p2':
    case 'penrose-p3': return (kind === 0 || kind === 1) && (vertices === 3 || vertices === 4);
    case 'ammann-beenker': return (kind === 0 || kind === 1) && vertices === 4;
    case 'square': return kind === 0 && vertices === 4;
    case 'triangular': return (kind === 0 || kind === 1) && vertices === 3;
    case 'hexagonal': return kind === 0 && vertices === 6;
    case 'truncated-square': return (kind === 0 && (vertices === 4 || vertices === 8)) ||
      (kind === 1 && vertices === 4);
    case 'trihexagonal': return (kind === 0 && vertices === 6) || (kind === 1 && vertices === 3);
    case 'elongated-triangular': return (kind === 0 && vertices === 4) || (kind === 1 && vertices === 3);
    case 'snub-hexagonal': return (kind === 0 && vertices === 3) || (kind === 1 && vertices === 6);
    case 'truncated-hexagonal': return (kind === 0 && vertices === 12) || (kind === 1 && vertices === 3);
    case 'snub-square': return (kind === 0 && vertices === 4) || (kind === 1 && vertices === 3);
    case 'rhombitrihexagonal': return (kind === 0 && vertices === 6) ||
      (kind === 1 && vertices === 4) || (kind === 2 && vertices === 3);
    case 'truncated-trihexagonal': return (kind === 0 && vertices === 6) ||
      (kind === 1 && vertices === 4) || (kind === 2 && vertices === 12);
  }
}

export function decodeGeneratorBuffer(
  buffer: ArrayLike<number>,
  request: GeneratorRequest,
): Tile[] {
  const tiles: Tile[] = [];
  forEachGeneratorRecord(buffer, request, (offset, vertexCount, kind) => {
    const vertices: Point[] = [];
    for (let index = 0; index < vertexCount; index++) {
      vertices.push({ x: buffer[offset + index * 2], y: buffer[offset + index * 2 + 1] });
    }
    tiles.push(makeTile(vertices, kind));
  });
  return tiles;
}

/** Visits validated records using the offset of their first coordinate. */
export function forEachGeneratorRecord(
  buffer: ArrayLike<number>,
  request: GeneratorRequest,
  visit: (offset: number, vertexCount: number, kind: number) => void,
): void {
  for (let offset = 0; offset < buffer.length;) {
    const kind = buffer[offset++];
    const vertexCount = buffer[offset++];
    if (!finiteKind(kind, request) ||
        !Number.isInteger(vertexCount) ||
        !validTileShape(request, kind, vertexCount) ||
        offset + vertexCount * 2 > buffer.length) {
      throw new Error('Generator backend returned a malformed tile buffer.');
    }
    for (let index = 0; index < vertexCount; index++) {
      const x = buffer[offset + index * 2];
      const y = buffer[offset + index * 2 + 1];
      if (!Number.isFinite(x) || !Number.isFinite(y)) {
        throw new Error('Generator backend returned non-finite coordinates.');
      }
    }
    visit(offset, vertexCount, kind);
    offset += vertexCount * 2;
  }
}

/** Compact records intersecting the request in place, retaining original coordinates. */
export function filterGeneratorBuffer(
  values: Float64Array,
  request: GeneratorRequest,
): Float64Array {
  let write = 0;
  forEachGeneratorRecord(values, request, (offset, count) => {
    let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
    for (let index = 0; index < count; index++) {
      const x = values[offset + index * 2];
      const y = values[offset + index * 2 + 1];
      minX = Math.min(minX, x);
      minY = Math.min(minY, y);
      maxX = Math.max(maxX, x);
      maxY = Math.max(maxY, y);
    }
    const { bounds } = request;
    const intersects = request.tiling === 'square'
      ? maxX > bounds.minX && minX < bounds.maxX && maxY > bounds.minY && minY < bounds.maxY
      : maxX >= bounds.minX && minX <= bounds.maxX && maxY >= bounds.minY && minY <= bounds.maxY;
    if (intersects) {
      const start = offset - 2;
      const end = offset + count * 2;
      values.copyWithin(write, start, end);
      write += end - start;
    }
  });
  return values.subarray(0, write);
}

export function encodeGeneratorTiles(
  request: GeneratorRequest,
  tiles: Tile[],
): Float64Array {
  const values: number[] = [];
  for (const tile of tiles) {
    const kind = tile.colorIndex ?? 0;
    if (!finiteKind(kind, request) || !validTileShape(request, kind, tile.vertices.length)) {
      throw new Error('Cannot encode an invalid generator tile kind or vertex count.');
    }
    values.push(kind, tile.vertices.length);
    for (const vertex of tile.vertices) {
      values.push(vertex.x, vertex.y);
    }
  }
  return Float64Array.from(values);
}
