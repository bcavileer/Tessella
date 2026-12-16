import type { Chapter } from '../../../types';
import { GRUNBAUM_SHEPHARD_BOOK_1987 } from '@/content/references';

export const sortingTheEleven: Chapter = {
  title: 'Sorting the eleven',
  idea: 'Twenty-one corners satisfy the 360° rule, but only eleven can be the corner at every vertex of one tiling.',
  body: [
    'Writing the 360° rule with angles 180(1 − 2/n) gives an equation for k polygons meeting at a vertex: 1/n₁ + 1/n₂ + … + 1/nₖ = (k − 2)/2. Listing its whole-number solutions, taking order around the vertex into account, gives twenty-one possible corners. Each one closes up at a single point.',
    'Most of them cannot appear at every vertex of a single tiling. Take 3.7.42: 60° + 128 4⁄7° + 171 3⁄7° = 360°. The triangle at that vertex has three edges, and walking around it, its neighbours across successive edges would have to alternate between a heptagon and a 42-gon. An odd number of edges cannot alternate between two kinds, so the corner fails at the next vertex. The same argument rules out every three-polygon corner 3.p.q with p ≠ q, and similar arguments dispose of the rest. Some excluded corners, such as 3.3.6.6, still appear in tilings that mix several kinds of vertex.',
    'Eleven survive as the one corner of a tiling in which every vertex looks alike. Three use one polygon: 3⁶, 4⁴ and 6³. Eight mix polygons: 3.6.3.6, 3.12.12, 4.8.8, 3.4.6.4, 4.6.12, 3.3.3.4.4, 3.3.4.3.4 and 3.3.3.3.6. The figure opens on 3.12.12, the truncated hexagonal tiling, where two dodecagons and a triangle meet; step through the tiling control to visit all eleven.',
  ],
  figure: {
    caption: 'The truncated hexagonal tiling, 3.12.12. Step through the tiling control to visit all eleven uniform tilings.',
    tiling: 'truncated-hexagonal',
    colorScheme: 'gradient',
    controls: ['tiling'],
  },
  fieldNote:
    'Branko Grünbaum and G. C. Shephard’s Tilings and Patterns (1987) gives the full enumeration of the eleven uniform tilings and the corners that fail.',
  sources: [GRUNBAUM_SHEPHARD_BOOK_1987],
  proofBoundary: {
    proved:
      'Exact model: for each of the eleven specifications, Lean proves the stated vertex code at every vertex, that every vertex looks like every other vertex, and that the tiles cover the plane without overlap. The figure’s 3.12.12 is one of those eleven.',
    open:
      'Lean does not prove that these eleven are the only ones, nor the twenty-one-corner count. Runtime correspondence: the drawn tilings come from the exact specifications through an unproved floating-point transform.',
    leanLinks: [
      { label: 'Truncated hexagonal vertex code', path: 'Tessella/Proofs/Tilings/Periodic/VertexConfig.lean', theorem: 'truncatedHexagonal_vertex_configuration' },
      { label: 'Every truncated hexagonal vertex is alike', path: 'Tessella/Proofs/Tilings/Periodic/Symmetry.lean', theorem: 'truncatedHexagonal_vertex_transitive' },
      { label: 'Truncated hexagonal tiles fill the plane', path: 'Tessella/Proofs/Tilings/Periodic/Geometry.lean', theorem: 'truncatedHexagonal_polygons_tile_plane' },
    ],
  },
};
