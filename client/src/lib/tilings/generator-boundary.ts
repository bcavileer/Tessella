import { PatternParameters, Point, Tile, TilingType } from '@/types/tiling';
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

export interface AmmannBeenkerGeneratorRequest {
  tiling: 'ammann-beenker';
  bounds: Bounds;
  detailBounds?: Bounds;
  tileSize: number;
}

export type PeriodicTiling = Exclude<TilingType, 'penrose' | 'ammann-beenker'>;

export interface PeriodicGeneratorRequest {
  tiling: PeriodicTiling;
  bounds: Bounds;
  tileSize: number;
  params?: PatternParameters;
}

export type GeneratorRequest =
  P2GeneratorRequest | P3GeneratorRequest | AmmannBeenkerGeneratorRequest | PeriodicGeneratorRequest;

export const GENERATOR_BOUNDARY_CONTRACT = `Generate periodic, Ammann-Beenker or Penrose P2/P3 tiles as one flat Float64 buffer.
For each tile emit [kind, vertexCount, x0, y0, ..., xN, yN]. Coordinates use
finite world-space units. P2 kind 0 is a kite half/full kite and kind 1 is a
dart half/full dart; paired quads use cyclic vertex order [a1, seam-b,
a2, seam-c], while an unmatched boundary half appears as the triangle
[a, b, c]. Periodic kinds follow each tiling's shape colors; rhombitrihexagonal
uses kind 0=hexagon, 1=square, 2=triangle. The viewport box is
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
    (request.tiling === 'penrose-p2' || request.tiling === 'penrose-p3' ||
      request.tiling === 'ammann-beenker'
      ? kind === 0 || kind === 1
      : kind === 0 || kind === 1 || kind === 2);
}

function validTileShape(request: GeneratorRequest, kind: number, vertices: number): boolean {
  switch (request.tiling) {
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
  }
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
        !validTileShape(request, kind, vertexCount) ||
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
