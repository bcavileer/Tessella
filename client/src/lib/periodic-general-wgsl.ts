import { geometryVisibleBounds, RenderOptions } from '@/lib/tiling-algorithms';
import { Bounds } from '@/lib/tilings/geometry';
import { PeriodicTiling } from '@/lib/tilings/generator-boundary';
import { periodicVariant } from '@/lib/tilings/generator-backends';
import { EDGE_KEY_LIMIT, EDGE_KEY_SCALE } from './gpu-edge-keys';
import { periodicShaderSupported } from './periodic-wgsl';

type Quadratic = [number, number];
type ExactPoint = [Quadratic, Quadratic];
type Frame = [number, number, number, number, number, number];

export interface GeneralPeriodicMetadata {
  radicand: number;
  u: ExactPoint;
  v: ExactPoint;
  tiles: ExactPoint[][];
  frames: Frame[];
  edgeCount: number;
  shaderHash: number;
}

export interface GeneralPeriodicAssets {
  shader: string;
  metadata: GeneralPeriodicMetadata;
}

export interface GeneralPeriodicWindow {
  minI: number;
  minJ: number;
  countI: number;
  countJ: number;
  origin: { x: number; y: number };
  frame: Frame;
  bounds: Bounds;
}

const MAX_DRAW_CELLS = 1_000_000;
const MAX_DRAW_INSTANCES = 3_000_000;
const MAX_RELATIVE_INDEX = 1_000_000;

function isExactPoint(value: unknown): value is ExactPoint {
  return Array.isArray(value) && value.length === 2 && value.every((coordinate) =>
    Array.isArray(coordinate) && coordinate.length === 2 &&
    coordinate.every((coefficient) => Number.isSafeInteger(coefficient)));
}

function decodeFrame(value: unknown): Frame | null {
  if (!Array.isArray(value) || value.length !== 6) return null;
  const buffer = new DataView(new ArrayBuffer(8));
  const numbers: number[] = [];
  for (const bits of value) {
    if (typeof bits !== 'string' || !/^(0|[1-9]\d{0,19})$/.test(bits)) return null;
    const integer = BigInt(bits);
    if (integer > BigInt('18446744073709551615')) return null;
    buffer.setBigUint64(0, integer);
    const number = buffer.getFloat64(0);
    if (!Number.isFinite(number)) return null;
    numbers.push(number);
  }
  return [numbers[0], numbers[1], numbers[2], numbers[3], numbers[4], numbers[5]];
}

function parseMetadata(value: unknown): GeneralPeriodicMetadata {
  if (!value || typeof value !== 'object') throw new Error('Periodic shader metadata is invalid.');
  const data = value as Record<string, unknown>;
  if ((data.radicand !== 2 && data.radicand !== 3) || !isExactPoint(data.u) || !isExactPoint(data.v) ||
      !Array.isArray(data.tiles) || data.tiles.length === 0 || data.tiles.length > 32 ||
      !data.tiles.every((tile) => Array.isArray(tile) && tile.length >= 3 && tile.length <= 12 &&
        tile.every(isExactPoint)) ||
      !Array.isArray(data.frameBits) || data.frameBits.length === 0 || data.frameBits.length > 3 ||
      typeof data.edgeCount !== 'number' || !Number.isSafeInteger(data.edgeCount) ||
      data.edgeCount < 1 || data.edgeCount > 192 ||
      typeof data.shaderHash !== 'number' || !Number.isInteger(data.shaderHash) ||
      data.shaderHash < 0 || data.shaderHash > 0xffffffff) {
    throw new Error('Periodic shader metadata is invalid.');
  }
  const frames = data.frameBits.map(decodeFrame);
  if (frames.some((frame) => frame === null)) throw new Error('Periodic shader frame is invalid.');
  return {
    radicand: data.radicand, u: data.u, v: data.v, tiles: data.tiles,
    frames: frames.filter((frame): frame is Frame => frame !== null),
    edgeCount: data.edgeCount, shaderHash: data.shaderHash,
  };
}

function cutSquareIsZero(options: RenderOptions): boolean {
  const level = options.patternParams?.truncationLevel ?? 1;
  return level * ((options.tileSize * 2) / (2 + Math.sqrt(2))) < 1e-9;
}

const assetCache = new Map<string, Promise<GeneralPeriodicAssets>>();
export function loadGeneralPeriodicAssets(
  type: PeriodicTiling, options: RenderOptions,
): Promise<GeneralPeriodicAssets> {
  const name = type === 'truncated-square' && cutSquareIsZero(options) ? `${type}-zero` : type;
  const existing = assetCache.get(name);
  if (existing) return existing;
  const loading = (async () => {
    const base = `${import.meta.env.BASE_URL}lean-wgsl/periodic-${name}`;
    const [shaderResponse, metadataResponse] = await Promise.all([fetch(`${base}.wgsl`), fetch(`${base}.json`)]);
    if (!shaderResponse.ok || !metadataResponse.ok) {
      throw new Error(`Lean-generated ${name} shader assets are unavailable. Run npm run build:wgsl.`);
    }
    const shader = await shaderResponse.text();
    const metadata = parseMetadata(await metadataResponse.json());
    let signature = 2166136261;
    const bytes = new TextEncoder().encode(shader);
    for (let index = 0; index < bytes.length; index++) {
      signature = Math.imul(signature ^ bytes[index], 16777619) >>> 0;
    }
    if (signature !== metadata.shaderHash) throw new Error('Lean-generated shader and metadata do not match.');
    return { shader, metadata };
  })().catch((error) => {
    assetCache.delete(name);
    throw error;
  });
  assetCache.set(name, loading);
  return loading;
}

export function generalPeriodicWindowForBounds(
  type: PeriodicTiling, options: RenderOptions, bounds: Bounds, metadata: GeneralPeriodicMetadata,
  maxInstances = MAX_DRAW_INSTANCES, maxCells = MAX_DRAW_CELLS,
): GeneralPeriodicWindow | null {
  if (!periodicShaderSupported(options) || !Number.isFinite(options.tileSize) || options.tileSize <= 0 ||
      !Number.isFinite(options.zoomLevel) || options.zoomLevel <= 0) return null;
  const truncation = options.patternParams?.truncationLevel ?? 1;
  if (type === 'truncated-square' && (!Number.isFinite(truncation) || truncation < 0 || truncation > 1)) return null;
  const variant = type === 'truncated-square' ? 0 : periodicVariant(type, options.patternParams);
  const original = metadata.frames[variant];
  if (!original) return null;
  const frame: Frame = [
    original[0] * options.tileSize, original[1] * options.tileSize,
    original[2] * options.tileSize, original[3] * options.tileSize,
    original[4] * options.tileSize, original[5] * options.tileSize,
  ];
  const root = Math.sqrt(metadata.radicand);
  const number = (q: Quadratic) => q[0] + q[1] * root;
  const vector = (point: ExactPoint) => {
    const x = number(point[0]), y = number(point[1]);
    return [frame[0] * x + frame[1] * y, frame[2] * x + frame[3] * y] as const;
  };
  const [ux, uy] = vector(metadata.u);
  const [vx, vy] = vector(metadata.v);
  const det = ux * vy - uy * vx;
  let reach = 0;
  const maxVertex = [[0, 0], [0, 0]];
  for (const tile of metadata.tiles) {
    for (const vertex of tile) {
      const [x, y] = vector(vertex);
      reach = Math.max(reach, Math.abs(x + frame[4]), Math.abs(y + frame[5]));
      for (let axis = 0; axis < 2; axis++) {
        for (let coefficient = 0; coefficient < 2; coefficient++) {
          maxVertex[axis][coefficient] = Math.max(maxVertex[axis][coefficient], Math.abs(vertex[axis][coefficient]));
          if (Math.abs(vertex[axis][coefficient]) + MAX_RELATIVE_INDEX *
              (Math.abs(metadata.u[axis][coefficient]) + Math.abs(metadata.v[axis][coefficient])) > 2147483647) {
            return null;
          }
        }
      }
    }
  }
  if (![ux, uy, vx, vy, det, reach, ...Object.values(bounds)].every(Number.isFinite) || det === 0) return null;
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
  const centerI = Math.round((minI + maxI) / 2), centerJ = Math.round((minJ + maxJ) / 2);
  const countI = maxI - minI + 1, countJ = maxJ - minJ + 1;
  if (![minI, maxI, minJ, maxJ, centerI, centerJ, countI, countJ, countI * countJ].every(Number.isSafeInteger) ||
      Math.max(Math.abs(centerI), Math.abs(centerJ)) > 2 ** 30 ||
      Math.max(centerI - minI, maxI - centerI, centerJ - minJ, maxJ - centerJ) > MAX_RELATIVE_INDEX ||
      countI * countJ > maxCells ||
      countI * countJ * Math.max(metadata.tiles.length, metadata.edgeCount) > maxInstances) return null;
  const coefficients = metadata.u.map((u, axis) => {
    const v = metadata.v[axis];
    const terms = [centerI * u[0], centerJ * v[0], centerI * u[1], centerJ * v[1]];
    if (!terms.every(Number.isSafeInteger)) return null;
    const a = terms[0] + terms[1], b = terms[2] + terms[3];
    if (!Number.isSafeInteger(a) || !Number.isSafeInteger(b)) return null;
    return { value: a + b * root, magnitude: Math.abs(a) + Math.abs(b) * root };
  });
  const x = coefficients[0], y = coefficients[1];
  if (!x || !y) return null;
  const origin = {
    x: frame[0] * x.value + frame[1] * y.value + frame[4],
    y: frame[2] * x.value + frame[3] * y.value + frame[5],
  };
  const relativeI = Math.max(centerI - minI, maxI - centerI);
  const relativeJ = Math.max(centerJ - minJ, maxJ - centerJ);
  const work = maxVertex.map((vertex, axis) =>
    vertex[0] + relativeI * Math.abs(metadata.u[axis][0]) + relativeJ * Math.abs(metadata.v[axis][0]) +
    root * (vertex[1] + relativeI * Math.abs(metadata.u[axis][1]) + relativeJ * Math.abs(metadata.v[axis][1])));
  const extent = Math.max(bounds.maxX - bounds.minX, bounds.maxY - bounds.minY, reach,
    Math.abs(frame[0]) * work[0] + Math.abs(frame[1]) * work[1],
    Math.abs(frame[2]) * work[0] + Math.abs(frame[3]) * work[1]);
  const originWork = Math.max(
    Math.abs(frame[0]) * x.magnitude + Math.abs(frame[1]) * y.magnitude + Math.abs(frame[4]),
    Math.abs(frame[2]) * x.magnitude + Math.abs(frame[3]) * y.magnitude + Math.abs(frame[5]),
  );
  if (![origin.x, origin.y].every(Number.isFinite) ||
      (extent * 2 ** -19 + originWork * Number.EPSILON * 64) *
        options.zoomLevel > 0.1) return null;
  return { minI: minI - centerI, minJ: minJ - centerJ, countI, countJ, origin, frame, bounds };
}

export function generalPeriodicWindow(
  type: PeriodicTiling, options: RenderOptions, width: number, height: number, metadata: GeneralPeriodicMetadata,
): GeneralPeriodicWindow | null {
  const pad = options.renderStyle.gridVisible ? options.renderStyle.gridWidth + 4 : 2;
  const frame = geometryVisibleBounds(type, options, width, height, pad, pad);
  if (!generalPeriodicWindowForBounds(type, options, frame, metadata)) return null;
  const bounds = geometryVisibleBounds(type, options, width, height, width * 0.75, height * 0.75);
  return generalPeriodicWindowForBounds(type, options, bounds, metadata, Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER) ??
    generalPeriodicWindowForBounds(type, options, frame, metadata, Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER);
}
