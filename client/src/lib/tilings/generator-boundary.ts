import { Point, Tile } from '@/types/tiling';
import { Bounds, makeTile } from './geometry';

export type GeneratorBackendId = 'typescript' | 'native';

export interface P2GeneratorRequest {
  tiling: 'penrose-p2';
  bounds: Bounds;
  tileSize: number;
  detail: number;
}

export interface P3GeneratorRequest {
  tiling: 'penrose-p3';
  bounds: Bounds;
  tileSize: number;
  detail: number;
}

export interface RhombitrihexagonalGeneratorRequest {
  tiling: 'rhombitrihexagonal';
  bounds: Bounds;
  tileSize: number;
}

export type GeneratorRequest =
  P2GeneratorRequest | P3GeneratorRequest | RhombitrihexagonalGeneratorRequest;

export const GENERATOR_BOUNDARY_CONTRACT = `Generate P2 tiles for (viewport box, tile size, detail) as one flat Float64 buffer.
For each tile emit [kind, vertexCount, x0, y0, ..., xN, yN]. Coordinates use
finite world-space units. P2 kind 0 is a kite half/full kite and kind 1 is a
dart half/full dart; paired quads use cyclic vertex order [a1, seam-b,
a2, seam-c], while an unmatched boundary half appears as the triangle
[a, b, c]. Rhombitrihexagonal requests use kind 0=hexagon, 1=square,
2=triangle and preserve the backend's cyclic vertex order. The viewport box is
the final intersection target; subdivision may use a padded planning box.`;

export interface GeneratorBackend {
  readonly id: GeneratorBackendId;
  readonly label: string;
  available(): boolean | Promise<boolean>;
  generate(request: GeneratorRequest): Promise<Float64Array> | Float64Array;
}

export interface ActiveGeneratorBackend {
  id: GeneratorBackendId;
  fallbackReason?: string;
}

/** Backend used by the tiling registry entries, which are TypeScript generators. */
export const REGISTRY_GENERATOR_BACKEND: ActiveGeneratorBackend = { id: 'typescript' };

export function finiteKind(kind: unknown, request: GeneratorRequest): kind is number {
  return Number.isInteger(kind) &&
    (request.tiling === 'penrose-p2' || request.tiling === 'penrose-p3'
      ? kind === 0 || kind === 1
      : kind === 0 || kind === 1 || kind === 2);
}

export function decodeGeneratorBuffer(
  buffer: ArrayLike<number>,
  request: GeneratorRequest,
): Tile[] {
  const values = Array.from(buffer);
  const tiles: Tile[] = [];
  for (let offset = 0; offset < values.length;) {
    const kind = values[offset++];
    const vertexCount = values[offset++];
    if (!finiteKind(kind, request) ||
        !Number.isInteger(vertexCount) ||
        (vertexCount !== 3 && vertexCount !== 4 && vertexCount !== 6) ||
        offset + vertexCount * 2 > values.length) {
      throw new Error('Generator backend returned a malformed tile buffer.');
    }
    const vertices: Point[] = [];
    for (let index = 0; index < vertexCount; index++) {
      const x = values[offset++];
      const y = values[offset++];
      if (!Number.isFinite(x) || !Number.isFinite(y)) {
        throw new Error('Generator backend returned non-finite coordinates.');
      }
      vertices.push({ x, y });
    }
    tiles.push(makeTile(vertices, kind));
  }
  return tiles;
}

export function encodeGeneratorTiles(
  request: GeneratorRequest,
  tiles: Tile[],
): Float64Array {
  const values: number[] = [];
  for (const tile of tiles) {
    const kind = tile.colorIndex ?? 0;
    if (!finiteKind(kind, request)) {
      throw new Error('Cannot encode an invalid generator tile kind.');
    }
    values.push(kind, tile.vertices.length);
    for (const vertex of tile.vertices) {
      values.push(vertex.x, vertex.y);
    }
  }
  return Float64Array.from(values);
}

function reason(cause: unknown): string {
  return cause instanceof Error ? cause.message : String(cause);
}

export async function generateWithBackend(
  request: GeneratorRequest,
  preferred: GeneratorBackend,
  fallback: GeneratorBackend,
): Promise<{ tiles: Tile[]; backend: ActiveGeneratorBackend }> {
  try {
    if (!(await preferred.available())) {
      throw new Error(`${preferred.label} is unavailable`);
    }
    const buffer = await preferred.generate(request);
    const tiles = decodeGeneratorBuffer(buffer, request);
    return { tiles, backend: { id: preferred.id } };
  } catch (cause) {
    if (fallback.id === preferred.id) throw cause;
    const fallbackReason = `${preferred.label}: ${reason(cause)}`;
    if (!(await fallback.available())) {
      throw new Error(`${fallbackReason}; ${fallback.label} is unavailable`);
    }
    const buffer = await fallback.generate(request);
    const tiles = decodeGeneratorBuffer(buffer, request);
    return { tiles, backend: { id: fallback.id, fallbackReason } };
  }
}
