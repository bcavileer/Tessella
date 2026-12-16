import type { Chapter } from '../../../types';
import { GRUNBAUM_SHEPHARD_BOOK_1987, RAO_PENTAGONS_2017 } from '@/content/references';

export const shapesThatTileOnTheirOwn: Chapter = {
  title: 'Shapes that tile on their own',
  idea: 'Every triangle and every quadrilateral tiles the plane, but among convex shapes the possibilities stop at six sides.',
  body: [
    'Take any triangle, rotate a copy by 180° about the midpoint of one side, and the two make a parallelogram. Parallelograms stack in rows, and rows stack into a plane. The same half-turn trick works for any quadrilateral, convex or not: copies rotated about the midpoints of each side fill the plane, because the four angles at each vertex are the quadrilateral’s own four, which sum to 360°.',
    'The figure is a triangle tiling with a shape control. Switch between equilateral, isosceles and scalene triangles: every version still closes up. At each vertex six triangles meet, two copies of each of the three angles, and any triangle’s angles sum to 180°, so two sets make 360°.',
    'Beyond four sides the answer depends on the shape. Exactly three families of convex hexagons tile, and fifteen families of convex pentagons, a list proved complete in 2017.',
    'No convex polygon with seven or more sides tiles the plane. For an edge-to-edge tiling, take a large, simply connected patch of T tiles with B edges along its boundary. The tiles contribute at least 7T sides; each interior edge is counted twice and each boundary edge once, so the patch has at least (7T + B) / 2 edges. Every interior vertex has at least three incident edges. Together with Euler’s formula, V − E + T = 1, this gives at most 3T + B − 3 edges. The two bounds force T ≤ B − 6, impossible for large disk-like patches, where the number of tiles grows faster than the boundary. This count covers edge-to-edge tilings; non-edge-to-edge tilings require an additional argument.',
  ],
  figure: {
    caption: 'Switch the triangle shape. Equilateral, isosceles and scalene triangles all tile, two of each angle at every vertex.',
    tiling: 'triangular',
    patternParams: { triangleType: 'scalene' },
    colorScheme: 'ocean',
    controls: ['triangleType'],
  },
  fieldNote:
    'Marjorie Rice, an amateur with no formal training past high school, found four new types of tiling pentagon in the 1970s after reading Martin Gardner’s column in Scientific American.',
  sources: [GRUNBAUM_SHEPHARD_BOOK_1987, RAO_PENTAGONS_2017],
  proofBoundary: {
    proved:
      'Exact model: Lean proves that the equilateral triangle specification covers the plane with disjoint interiors. The isosceles and scalene variants are not in the exact model.',
    open:
      'The general triangle and quadrilateral argument, the pentagon and hexagon classifications, and the seven-side bound are not formalised. Runtime correspondence: the isosceles and scalene drawings are runtime-only, and the equilateral one shares the unproved floating-point step.',
    leanLinks: [
      { label: 'Equilateral triangles fill the plane', path: 'Tessella/Proofs/Tilings/Periodic/Geometry.lean', theorem: 'triangular_polygons_tile_plane' },
    ],
  },
};
