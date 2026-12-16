import { SceneGeometry } from '@/tilings/scene/visible-geometry';
import { Point, Tile } from '@/tilings/generate/polygon';

export interface TransferredGeometry {
  values: Float64Array;
  colors: (string | null)[];
}

export function encodeGeometry(scene: SceneGeometry[]): TransferredGeometry {
  let length = 0;
  for (const { tile, vertices } of scene) {
    if (tile.vertices.length !== vertices.length) {
      throw new Error('Tile and fill vertex counts differ.');
    }
    length += 4 + 4 * vertices.length;
  }
  const values = new Float64Array(length);
  const colors: (string | null)[] = [];
  let offset = 0;
  for (const { tile, vertices } of scene) {
    values[offset++] = vertices.length;
    values[offset++] = tile.center.x;
    values[offset++] = tile.center.y;
    values[offset++] = tile.colorIndex ?? NaN;
    for (const point of tile.vertices) {
      values[offset++] = point.x;
      values[offset++] = point.y;
    }
    for (const point of vertices) {
      values[offset++] = point.x;
      values[offset++] = point.y;
    }
    colors.push(tile.color ?? null);
  }
  return { values, colors };
}

function* readGeometry(data: TransferredGeometry): Generator<SceneGeometry> {
  if (!(data.values instanceof Float64Array) || !Array.isArray(data.colors)) {
    throw new Error('Invalid transferred geometry.');
  }
  const { values, colors } = data;
  let offset = 0;
  const readPoint = (): Point => {
    const x = values[offset++];
    const y = values[offset++];
    if (!Number.isFinite(x) || !Number.isFinite(y)) throw new Error('Invalid geometry coordinate.');
    return { x, y };
  };
  for (const color of colors) {
    if (offset + 4 > values.length || (color !== null && typeof color !== 'string')) {
      throw new Error('Invalid geometry metadata.');
    }
    const count = values[offset++];
    const center = readPoint();
    const colorIndex = values[offset++];
    if (!Number.isSafeInteger(count) || count < 3 || count > (values.length - offset) / 4 ||
        (!Number.isNaN(colorIndex) && !Number.isFinite(colorIndex))) {
      throw new Error('Invalid geometry vertex count or color index.');
    }
    const tileVertices: Point[] = [];
    const vertices: Point[] = [];
    for (let i = 0; i < count; i++) tileVertices.push(readPoint());
    for (let i = 0; i < count; i++) vertices.push(readPoint());
    const tile: Tile = { vertices: tileVertices, center };
    if (!Number.isNaN(colorIndex)) tile.colorIndex = colorIndex;
    if (color !== null) tile.color = color;
    yield { tile, vertices };
  }
  if (offset !== values.length) throw new Error('Unexpected transferred geometry data.');
}

export function decodeGeometry(data: TransferredGeometry): SceneGeometry[] {
  return Array.from(readGeometry(data));
}

export async function decodeGeometryAsync(
  data: TransferredGeometry, isCurrent: () => boolean,
): Promise<SceneGeometry[] | null> {
  const scene: SceneGeometry[] = [];
  let sliceStart = performance.now();
  const iterator = readGeometry(data);
  for (let next = iterator.next(); !next.done; next = iterator.next()) {
    if ((scene.length & 127) === 0) {
      if (!isCurrent()) return null;
      if (performance.now() - sliceStart >= 8) {
        await new Promise<void>((resolve) => setTimeout(resolve, 0));
        if (!isCurrent()) return null;
        sliceStart = performance.now();
      }
    }
    scene.push(next.value);
  }
  return isCurrent() ? scene : null;
}
