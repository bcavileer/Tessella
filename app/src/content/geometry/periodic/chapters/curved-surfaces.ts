import type { Chapter } from '../../../types';
import { COXETER_ESCHER_1979 } from '@/content/references';

export const curvedSurfaces: Chapter = {
  title: 'Curved surfaces',
  idea: 'A corner angle shortfall describes local positive curvature; a closed convex polyhedron has total angular defect 720°.',
  body: [
    'Three squares around one point make 270°, leaving a 90° angular defect. That shortfall describes local positive curvature; by itself it does not guarantee a closed solid. Arrange the same corner at all eight vertices and the squares make a cube. For every convex polyhedron, all the defects add to exactly 720°: the cube has eight of 90°, and the regular dodecahedron has twenty of 36°, since three pentagons meet at 324°.',
    'The same counting finds all five regular solids. Corners of three, four or five triangles, three squares, or three pentagons fall short of 360°. Six triangles, four squares or three hexagons reach exactly 360° and lie flat: those are the regular tilings of the plane, which in this sense are the next members of the same families.',
    'Go past 360° and the surface must ruffle. Seven flat equilateral triangles at a vertex make 420° and buckle. The hyperbolic plane resolves this: there triangles have angle sums below 180°, so seven equilateral triangles with angles of 360°/7 ≈ 51.43° fit around every vertex, and space spreads out faster than in flat geometry. There are infinitely many regular tilings of the hyperbolic plane, one for every pair p, q with 1/p + 1/q < 1/2.',
  ],
  fieldNote:
    'M. C. Escher’s Circle Limit woodcuts (1958–1960) were prompted by a hyperbolic tiling diagram in a paper by the geometer H. S. M. Coxeter.',
  sources: [COXETER_ESCHER_1979],
  proofBoundary: {
    proved:
      'Exact model: Lean models only the flat Euclidean plane. Within it, the eleven specifications are proved to have their stated vertex codes, and the square spec has 4.4.4.4 at every vertex.',
    open:
      'Spheres, polyhedra, angular defect and hyperbolic tilings are not formalised. Runtime correspondence: not applicable, since this chapter draws nothing.',
    leanLinks: [
      { label: 'Every square-grid vertex is 4.4.4.4', path: 'Tessella/Proofs/Tilings/Periodic/VertexConfig.lean', theorem: 'square_vertex_configuration' },
    ],
  },
};
