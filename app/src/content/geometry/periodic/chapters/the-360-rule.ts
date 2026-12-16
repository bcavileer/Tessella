import type { Chapter } from '../../../types';
import { GRUNBAUM_SHEPHARD_BOOK_1987, KEPLER_HARMONICES_MUNDI } from '@/content/references';

export const the360Rule: Chapter = {
  title: 'The 360° rule',
  idea: 'Where tiles meet at a point with no gap and no overlap, their angles add up to exactly 360°.',
  body: [
    'A regular polygon with n sides has interior angles of 180(n − 2)/n degrees: 60° for a triangle, 90° for a square, 108° for a pentagon, 120° for a hexagon, 135° for an octagon and 150° for a dodecagon. At a vertex of an edge-to-edge tiling, the corners meeting there must close up a full turn, so their angles sum to 360°.',
    'Six triangles do it, 6 × 60°, and so do four squares and three hexagons. Pentagons cannot: three leave a 36° gap and four overlap by 72°. Mixed corners work too. A square, a hexagon and a dodecagon give 90° + 120° + 150° = 360°, and that corner is the one in the figure.',
    'The figure opens on the truncated trihexagonal tiling, where every vertex joins one square, one hexagon and one dodecagon. Pick any vertex and add up the three angles. Then switch to other tilings with the control and repeat the sum: the shapes change, the total never does.',
  ],
  figure: {
    caption: 'At each vertex a square, a hexagon and a dodecagon meet: 90° + 120° + 150° = 360°. Switch tilings and add again.',
    tiling: 'truncated-trihexagonal',
    colorScheme: 'rainbow',
    controls: ['tiling'],
  },
  fieldNote:
    'In Harmonices Mundi (1619) Johannes Kepler worked through the ways regular polygons can surround a point and described all eleven tilings in which every vertex is alike.',
  sources: [KEPLER_HARMONICES_MUNDI, GRUNBAUM_SHEPHARD_BOOK_1987],
  proofBoundary: {
    proved:
      'Exact model: Lean proves that every vertex of the exact truncated trihexagonal specification is surrounded by a closed fan of a square, a hexagon and a dodecagon, and that the tiles of that specification cover the plane with disjoint interiors.',
    open:
      'The angle-sum rule itself is not stated as a separate theorem; it is a consequence of the checked fan. Runtime correspondence: the browser draws the same exact specification through a floating-point transform with no coverage proof.',
    leanLinks: [
      { label: 'Every vertex is 4.6.12', path: 'Tessella/Proofs/Tilings/Periodic/VertexConfig.lean', theorem: 'truncatedTrihexagonal_vertex_configuration' },
      { label: 'Truncated trihexagonal tiles fill the plane', path: 'Tessella/Proofs/Tilings/Periodic/Geometry.lean', theorem: 'truncatedTrihexagonal_polygons_tile_plane' },
    ],
  },
};
