import { Point, Tile } from '@/types/tiling';

function finiteFloat(value: unknown): value is number {
  return typeof value === 'number' && Number.isFinite(value);
}

export function decodeLeanTiles(values: unknown): Tile[] {
  if (!Array.isArray(values) || !values.every(finiteFloat)) {
    throw new Error('Lean geometry returned an invalid float buffer.');
  }
  const tiles: Tile[] = [];
  for (let offset = 0; offset < values.length;) {
    const sideCount = values[offset++];
    const vertexCount = values[offset++];
    if (
      !Number.isInteger(sideCount) || sideCount < 3 ||
      !Number.isInteger(vertexCount) || vertexCount !== sideCount ||
      offset + vertexCount * 2 > values.length
    ) {
      throw new Error('Lean geometry returned a malformed tile.');
    }
    const vertices: Point[] = [];
    for (let i = 0; i < vertexCount; i++) {
      vertices.push({ x: values[offset++], y: values[offset++] });
    }
    const center = vertices.reduce(
      (sum, point) => ({
        x: sum.x + point.x / vertexCount,
        y: sum.y + point.y / vertexCount,
      }),
      { x: 0, y: 0 },
    );
    tiles.push({
      vertices,
      center,
      colorIndex: sideCount === 6 ? 0 : sideCount === 4 ? 1 : 2,
    });
  }
  return tiles;
}
