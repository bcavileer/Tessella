import { PatternParameters, Tile } from '@/types/tiling';
import { Bounds, forEachLatticeCell, makeTile, regularPolygon } from './geometry';
import { TilingEntry } from './types';

/**
 * Snub hexagonal tiling (3.3.3.3.6). Start with a triangular lattice and
 * replace the six triangles around every seventh lattice vertex with a
 * regular hexagon. Each remaining vertex is incident to one hexagon and
 * four equilateral triangles.
 */
function generate(
  bounds: Bounds,
  tileSize: number,
  params: PatternParameters
): Tile[] {
  const s = tileSize;
  const u = { x: s, y: 0 };
  const v = { x: s / 2, y: (Math.sqrt(3) * s) / 2 };
  // Reflection across the x-axis maps triangular indices (i, j) to (i+j, -j).
  const centerSlope = params.snubChirality === 'left' ? -2 : 3;
  const isHexCenter = (i: number, j: number) =>
    ((i + centerSlope * j) % 7 + 7) % 7 === 0;
  const tiles: Tile[] = [];

  forEachLatticeCell(bounds, u, v, 3 * s, (p, i, j) => {
    if (isHexCenter(i, j)) {
      tiles.push(makeTile(regularPolygon(p, 6, s, 0), 1));
    }

    const firstIndices: [number, number][] = [
      [i, j],
      [i + 1, j],
      [i, j + 1],
    ];
    if (!firstIndices.some(([x, y]) => isHexCenter(x, y))) {
      tiles.push(makeTile([
        p,
        { x: p.x + u.x, y: p.y + u.y },
        { x: p.x + v.x, y: p.y + v.y },
      ], 0));
    }

    const secondIndices: [number, number][] = [
      [i + 1, j + 1],
      [i, j + 1],
      [i + 1, j],
    ];
    if (!secondIndices.some(([x, y]) => isHexCenter(x, y))) {
      tiles.push(makeTile([
        { x: p.x + u.x + v.x, y: p.y + u.y + v.y },
        { x: p.x + v.x, y: p.y + v.y },
        { x: p.x + u.x, y: p.y + u.y },
      ], 0));
    }
  });

  return tiles;
}

export const snubHexagonalTiling: TilingEntry = {
  id: 'snub-hexagonal',
  name: 'Snub Hexagonal',
  notation: '3.3.3.3.6',
  category: 'Semi-Regular',
  periodic: true,
  symmetryGroup: 'p6',
  description:
    'Four equilateral triangles and one regular hexagon meet at each vertex. The two chiral forms come from replacing alternate six-triangle clusters in opposite orientations.',
  controls: [
    {
      kind: 'select',
      key: 'snubChirality',
      label: 'Handedness',
      options: [
        { value: 'right', label: 'Right-handed' },
        { value: 'left', label: 'Left-handed (mirror)' },
      ],
      defaultValue: 'right',
    },
  ],
  generate,
};
