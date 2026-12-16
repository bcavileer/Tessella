import type { Chapter } from '../../../types';
import { CUNDY_ROLLETT_1951 } from '@/content/references';

export const readingVertexCodes: Chapter = {
  title: 'Reading vertex codes',
  idea: 'A vertex code lists the polygons around one corner in order, and the order matters as much as the count.',
  body: [
    'Walk once around a vertex and write down the number of sides of each polygon you pass. The square grid gives 4.4.4.4, written 4⁴. The truncated square tiling, with one square and two octagons at each corner, gives 4.8.8. Starting point and direction do not matter, so 8.4.8 and 8.8.4 name the same corner.',
    'Two tilings can use exactly the same polygons at each vertex and still differ. Both of the following have three triangles and two squares at every corner. In the elongated triangular tiling the three triangles are consecutive, 3.3.3.4.4. In the snub square tiling the squares are separated by triangles, 3.3.4.3.4. The angle sums agree, 3 × 60° + 2 × 90° = 360°, but the tilings look nothing alike.',
    'The figure shows the snub square tiling. Walk around any vertex: triangle, triangle, square, triangle, square. Then switch to the elongated triangular tiling and walk again: three triangles in a row, then two squares. The code records that difference and the angle sum alone does not.',
  ],
  figure: {
    caption: 'Around each vertex of the snub square tiling: triangle, triangle, square, triangle, square, or 3.3.4.3.4.',
    tiling: 'snub-square',
    colorScheme: 'neon',
    controls: ['tiling'],
  },
  fieldNote:
    'The dotted vertex notation was popularised by H. Martyn Cundy and A. P. Rollett in their 1951 book Mathematical Models, and is often named after them.',
  sources: [CUNDY_ROLLETT_1951],
  proofBoundary: {
    proved:
      'Exact model: Lean proves that every vertex of the snub square specification has the cyclic fan 3.3.4.3.4 and every vertex of the elongated triangular specification has 3.3.3.4.4, each up to rotation or reversal of the list, in the exact coordinates and in the real plane.',
    open:
      'Lean does not prove that two tilings with different codes are not congruent; that conclusion is read from the codes. Runtime correspondence: drawing goes through floating point, and only input guards are proved.',
    leanLinks: [
      { label: 'Snub square vertex code', path: 'Tessella/Proofs/Tilings/Periodic/VertexConfig.lean', theorem: 'snubSquare_vertex_configuration' },
      { label: 'Snub square vertex code in the real plane', path: 'Tessella/Proofs/Tilings/Periodic/VertexConfig.lean', theorem: 'snubSquare_real_vertex_configuration' },
      { label: 'Elongated triangular vertex code', path: 'Tessella/Proofs/Tilings/Periodic/VertexConfig.lean', theorem: 'elongatedTriangular_vertex_configuration' },
      { label: 'Elongated triangular vertex code in the real plane', path: 'Tessella/Proofs/Tilings/Periodic/VertexConfig.lean', theorem: 'elongatedTriangular_real_vertex_configuration' },
    ],
  },
};
