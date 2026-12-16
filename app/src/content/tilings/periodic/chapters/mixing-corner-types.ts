import type { Chapter } from '../../../types';
import { GRUNBAUM_SHEPHARD_1977 } from '@/content/references';

export const mixingCornerTypes: Chapter = {
  title: 'Mixing corner types',
  idea: 'Allowing two or more kinds of vertex in one tiling opens a much larger family of regular-polygon tilings.',
  body: [
    'The eleven uniform tilings have one kind of vertex: a symmetry of the tiling can carry any vertex to any other. Relax that rule to allow exactly two classes of vertex under the tiling’s symmetries and you get the 2-uniform tilings. There are twenty of them, all still made of regular polygons meeting edge to edge.',
    'One example mixes 3⁶ and 3.3.3.3.6. Start from the triangle grid and, at the points of a suitably spaced lattice, replace a patch of six triangles with a single hexagon. Vertices away from the hexagons still see six triangles; vertices on a hexagon see four triangles and the hexagon. Both corners obey the 360° rule, and with the right spacing every vertex of each kind is equivalent to every other of that kind.',
    'The counts grow quickly. With three classes of vertex there are 61 tilings, with four there are 151 and with five there are 332. Counting vertex classes is not the same as counting vertex codes: some k-uniform tilings use the same code at vertices that no symmetry relates.',
  ],
  fieldNote:
    'In 1977 Branko Grünbaum and G. C. Shephard listed the twenty 2-uniform tilings in their Mathematics Magazine article “Tilings by regular polygons”.',
  sources: [GRUNBAUM_SHEPHARD_1977],
  proofBoundary: {
    proved:
      'Exact model: Lean covers only the eleven 1-uniform specifications, proving for each that every vertex is equivalent to every other under its symmetries.',
    open:
      'No k-uniform tiling with k ≥ 2 is modelled, and the counts 20, 61, 151 and 332 are taken from the literature. Runtime correspondence: not applicable, since nothing is drawn.',
    leanLinks: [
      { label: 'Vertex transitivity of the triangle grid', path: 'Tessella/Proofs/Tilings/Periodic/Symmetry.lean', theorem: 'triangular_vertex_transitive' },
      { label: 'Vertex transitivity of the snub hexagonal tiling', path: 'Tessella/Proofs/Tilings/Periodic/Symmetry.lean', theorem: 'snubHexagonal_vertex_transitive' },
    ],
  },
};
