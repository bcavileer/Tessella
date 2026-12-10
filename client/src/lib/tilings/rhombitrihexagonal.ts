import { generateLeanRhombitrihexagonal } from '../lean-geometry';
import { Bounds } from './geometry';
import { TilingEntry } from './types';

export const rhombitrihexagonalTiling: TilingEntry = {
  id: 'rhombitrihexagonal',
  name: 'Rhombitrihexagonal',
  notation: '3.4.6.4',
  category: 'Semi-Regular',
  periodic: true,
  symmetryGroup: 'p6m',
  description:
    'Triangles, squares and hexagons alternate in a cyclic 3.4.6.4 pattern at every vertex.',
  controls: [],
  generate: (bounds: Bounds, tileSize: number) =>
    generateLeanRhombitrihexagonal(
      bounds.minX,
      bounds.minY,
      bounds.maxX,
      bounds.maxY,
      tileSize,
    ),
};
