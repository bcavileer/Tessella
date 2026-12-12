import { geometryVisibleBounds, RenderOptions } from '@/lib/tiling-algorithms';
import { Bounds } from '@/lib/tilings/geometry';
import { EDGE_KEY_LIMIT, EDGE_KEY_SCALE } from './gpu-edge-keys';
import { gpuExperiments } from './gpu-experiments';

type Quadratic = [number, number];
type ExactPoint = [Quadratic, Quadratic];
const MAX_PERIODIC_DRAW_CELLS = 1_000_000;
interface Orientation {
  u: ExactPoint;
  v: ExactPoint;
  vertices: ExactPoint[];
}
interface Metadata {
  flat: Orientation;
  pointy: Orientation;
  shaderHash: number;
}

export interface PeriodicShaderAssets {
  shader: string;
  metadata: Metadata;
}

export interface HexWindow {
  minI: number;
  minJ: number;
  countI: number;
  countJ: number;
  origin: { x: number; y: number };
  bounds: Bounds;
  pointy: boolean;
}

function isExactPoint(value: unknown): value is ExactPoint {
  return Array.isArray(value) && value.length === 2 && value.every((coordinate) =>
    Array.isArray(coordinate) && coordinate.length === 2 &&
    coordinate.every((coefficient) => Number.isSafeInteger(coefficient)));
}

function isOrientation(value: unknown): value is Orientation {
  if (!value || typeof value !== 'object') return false;
  const entry = value as Record<string, unknown>;
  return isExactPoint(entry.u) && isExactPoint(entry.v) &&
    Array.isArray(entry.vertices) && entry.vertices.length === 6 && entry.vertices.every(isExactPoint);
}

let assetsPromise: Promise<PeriodicShaderAssets> | null = null;
export function loadPeriodicShaderAssets(): Promise<PeriodicShaderAssets> {
  return assetsPromise ??= (async () => {
    const base = `${import.meta.env.BASE_URL}lean-wgsl/`;
    const [shaderResponse, metadataResponse] = await Promise.all([
      fetch(`${base}hexagonal.wgsl`), fetch(`${base}hexagonal.json`),
    ]);
    if (!shaderResponse.ok || !metadataResponse.ok) {
      throw new Error('Lean-generated hexagonal shader assets are unavailable. Run npm run build:wgsl.');
    }
    const shader = await shaderResponse.text();
    const metadata: unknown = await metadataResponse.json();
    if (!metadata || typeof metadata !== 'object') {
      throw new Error('Lean-generated hexagonal metadata is invalid.');
    }
    const data = metadata as Record<string, unknown>;
    if (!isOrientation(data.flat) || !isOrientation(data.pointy) ||
        typeof data.shaderHash !== 'number' || !Number.isInteger(data.shaderHash) ||
        data.shaderHash < 0 || data.shaderHash > 0xffffffff) {
      throw new Error('Lean-generated hexagonal metadata is invalid.');
    }
    let signature = 2166136261;
    const bytes = new TextEncoder().encode(shader);
    for (let index = 0; index < bytes.length; index++) {
      signature = Math.imul(signature ^ bytes[index], 16777619) >>> 0;
    }
    if (signature !== data.shaderHash) throw new Error('Lean-generated shader and metadata do not match.');
    return { shader, metadata: { flat: data.flat, pointy: data.pointy, shaderHash: data.shaderHash } };
  })().catch((error) => {
    assetsPromise = null;
    throw error;
  });
}

export function periodicShaderSupported(options: RenderOptions): boolean {
  return (!options.renderStyle.gridVisible || gpuExperiments.gridDedup) &&
    options.motion?.colors !== 'staggered' &&
    (options.colorScheme !== 'custom' || options.customPalette?.mapping === 'shape');
}

function coordinate(value: Quadratic): number {
  return value[0] + value[1] * Math.sqrt(3);
}

export function hexWindow(
  options: RenderOptions, width: number, height: number, metadata: Metadata,
): HexWindow | null {
  const minimum = options.renderStyle.gridVisible ? options.renderStyle.gridWidth + 4 : 2;
  const frame = geometryVisibleBounds('hexagonal', options, width, height, minimum, minimum);
  if (!hexWindowForBounds(options, frame, metadata)) return null;
  const bounds = geometryVisibleBounds('hexagonal', options, width, height, width * 0.75, height * 0.75);
  return hexWindowForBounds(options, bounds, metadata, Number.MAX_SAFE_INTEGER) ??
    hexWindowForBounds(options, frame, metadata, Number.MAX_SAFE_INTEGER);
}

export function hexWindowForBounds(
  options: RenderOptions, bounds: Bounds, metadata: Metadata, maxCells = MAX_PERIODIC_DRAW_CELLS,
): HexWindow | null {
  if (!periodicShaderSupported(options) || !Number.isFinite(options.tileSize) || options.tileSize <= 0 ||
      !Number.isFinite(options.zoomLevel) || options.zoomLevel <= 0) return null;
  const pointy = options.patternParams?.hexOrientation !== 'flat';
  const orientation = metadata[pointy ? 'pointy' : 'flat'];
  const half = options.tileSize / 2;
  const [ux, uy] = orientation.u.map((q) => coordinate(q) * half);
  const [vx, vy] = orientation.v.map((q) => coordinate(q) * half);
  const det = ux * vy - uy * vx;
  const reach = Math.max(...orientation.vertices.flatMap((p) => p.map((q) => Math.abs(coordinate(q) * half))));
  if (![ux, uy, vx, vy, det, reach, bounds.minX, bounds.minY, bounds.maxX, bounds.maxY]
    .every(Number.isFinite) || det === 0) return null;
  // The packed renderer stops deduplicating original edges outside its i32 key range.
  if (options.renderStyle.gridVisible &&
      Math.max(Math.abs(bounds.minX), Math.abs(bounds.maxX), Math.abs(bounds.minY), Math.abs(bounds.maxY)) +
        reach + 1 >= EDGE_KEY_LIMIT / EDGE_KEY_SCALE) return null;
  const lattice = (x: number, y: number) => [(x * vy - y * vx) / det, (y * ux - x * uy) / det];
  const corners = [
    lattice(bounds.minX - reach, bounds.minY - reach), lattice(bounds.maxX + reach, bounds.minY - reach),
    lattice(bounds.minX - reach, bounds.maxY + reach), lattice(bounds.maxX + reach, bounds.maxY + reach),
  ];
  const minI = Math.floor(Math.min(...corners.map((p) => p[0]))) - 1;
  const maxI = Math.ceil(Math.max(...corners.map((p) => p[0]))) + 1;
  const minJ = Math.floor(Math.min(...corners.map((p) => p[1]))) - 1;
  const maxJ = Math.ceil(Math.max(...corners.map((p) => p[1]))) + 1;
  const centerI = Math.round((minI + maxI) / 2);
  const centerJ = Math.round((minJ + maxJ) / 2);
  const countI = maxI - minI + 1;
  const countJ = maxJ - minJ + 1;
  if (![minI, maxI, minJ, maxJ, centerI, centerJ, countI, countJ].every(Number.isSafeInteger) ||
      !Number.isSafeInteger(countI * countJ) ||
      Math.max(Math.abs(centerI), Math.abs(centerJ)) > 2 ** 30 ||
      Math.max(centerI - minI, maxI - centerI, centerJ - minJ, maxJ - centerJ) > 1_000_000 ||
      countI * countJ > maxCells) return null;
  const originAxis = (axis: 0 | 1) => {
    const u = orientation.u[axis], v = orientation.v[axis];
    if (![centerI * u[0], centerJ * v[0], centerI * u[1], centerJ * v[1],
      centerI * u[0] + centerJ * v[0], centerI * u[1] + centerJ * v[1]].every(Number.isSafeInteger)) {
      return NaN;
    }
    return (centerI * u[0] + centerJ * v[0] +
      (centerI * u[1] + centerJ * v[1]) * Math.sqrt(3)) * half;
  };
  const origin = { x: originAxis(0), y: originAxis(1) };
  const extent = Math.max(bounds.maxX - bounds.minX, bounds.maxY - bounds.minY, reach);
  // Conservative screen-space guard for shader f32 arithmetic and host f64 rebasing.
  if (![origin.x, origin.y].every(Number.isFinite) ||
      (extent * 2 ** -19 + Math.max(Math.abs(origin.x), Math.abs(origin.y)) * Number.EPSILON * 64) *
        options.zoomLevel > 0.1) return null;
  return { minI: minI - centerI, minJ: minJ - centerJ, countI, countJ, origin, bounds, pointy };
}
