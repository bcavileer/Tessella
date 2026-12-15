import type { BookPart } from '../types';

const VERTEX_CONFIG = 'TessellaProofs/Periodic/VertexConfig.lean';
const GEOMETRY = 'TessellaProofs/Periodic/TilingsGeometry.lean';
const SYMMETRY = 'TessellaProofs/Periodic/Symmetry.lean';

export const part2: BookPart = {
  number: 2,
  title: 'Building tilings',
  intro: 'Every corner of a tiling must close up to exactly 360°. Starting from that one rule, this part finds the eleven uniform tilings made of regular polygons, mixes corner types, asks which single shapes tile on their own, and bends the rule onto curved surfaces.',
  chapters: [
    {
      id: '2.1',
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
      proofBoundary: {
        proved:
          'Exact model: Lean proves that every vertex of the exact truncated trihexagonal specification is surrounded by a closed fan of a square, a hexagon and a dodecagon, and that the tiles of that specification cover the plane with disjoint interiors.',
        open:
          'The angle-sum rule itself is not stated as a separate theorem; it is a consequence of the checked fan. Runtime correspondence: the browser draws the same exact specification through a floating-point transform with no coverage proof. Viewport verified: no, nobody has proved that the frame shows every tile.',
        leanLinks: [
          { label: 'Every vertex is 4.6.12', path: VERTEX_CONFIG, theorem: 'truncatedTrihexagonal_vertex_configuration' },
          { label: 'Truncated trihexagonal tiles fill the plane', path: GEOMETRY, theorem: 'truncatedTrihexagonal_polygons_tile_plane' },
        ],
      },
    },
    {
      id: '2.2',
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
      proofBoundary: {
        proved:
          'Exact model: Lean proves that every vertex of the snub square specification has the cyclic fan 3.3.4.3.4 and every vertex of the elongated triangular specification has 3.3.3.4.4, each up to rotation or reversal of the list, in the exact coordinates and in the real plane.',
        open:
          'Lean does not prove that two tilings with different codes are not congruent; that conclusion is read from the codes. Runtime correspondence: drawing goes through floating point, and only input guards are proved. Viewport verified: no.',
        leanLinks: [
          { label: 'Snub square vertex code', path: VERTEX_CONFIG, theorem: 'snubSquare_vertex_configuration' },
          { label: 'Snub square vertex code in the real plane', path: VERTEX_CONFIG, theorem: 'snubSquare_real_vertex_configuration' },
          { label: 'Elongated triangular vertex code', path: VERTEX_CONFIG, theorem: 'elongatedTriangular_vertex_configuration' },
          { label: 'Elongated triangular vertex code in the real plane', path: VERTEX_CONFIG, theorem: 'elongatedTriangular_real_vertex_configuration' },
        ],
      },
    },
    {
      id: '2.3',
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
      proofBoundary: {
        proved:
          'Exact model: for each of the eleven specifications, Lean proves the stated vertex code at every vertex, that every vertex looks like every other vertex, and that the tiles cover the plane without overlap. The figure’s 3.12.12 is one of those eleven.',
        open:
          'Lean does not prove that these eleven are the only ones, nor the twenty-one-corner count. Runtime correspondence: the drawn tilings come from the exact specifications through an unproved floating-point transform. Viewport verified: no tiling is checked pixel by pixel.',
        leanLinks: [
          { label: 'Truncated hexagonal vertex code', path: VERTEX_CONFIG, theorem: 'truncatedHexagonal_vertex_configuration' },
          { label: 'Every truncated hexagonal vertex is alike', path: SYMMETRY, theorem: 'truncatedHexagonal_vertex_transitive' },
          { label: 'Truncated hexagonal tiles fill the plane', path: GEOMETRY, theorem: 'truncatedHexagonal_polygons_tile_plane' },
        ],
      },
    },
    {
      id: '2.4',
      title: 'Dual tilings',
      upcomingNote: 'This chapter will pair each uniform tiling with its dual, made by joining the centres of neighbouring tiles.',
    },
    {
      id: '2.5',
      title: 'Mixing corner types',
      idea: 'Allowing two or more kinds of vertex in one tiling opens a much larger family of regular-polygon tilings.',
      body: [
        'The eleven uniform tilings have one kind of vertex: a symmetry of the tiling can carry any vertex to any other. Relax that rule to allow exactly two classes of vertex under the tiling’s symmetries and you get the 2-uniform tilings. There are twenty of them, all still made of regular polygons meeting edge to edge.',
        'One example mixes 3⁶ and 3.3.3.3.6. Start from the triangle grid and, at the points of a suitably spaced lattice, replace a patch of six triangles with a single hexagon. Vertices away from the hexagons still see six triangles; vertices on a hexagon see four triangles and the hexagon. Both corners obey the 360° rule, and with the right spacing every vertex of each kind is equivalent to every other of that kind.',
        'The counts grow quickly. With three classes of vertex there are 61 tilings, with four there are 151 and with five there are 332. Counting vertex classes is not the same as counting vertex codes: some k-uniform tilings use the same code at vertices that no symmetry relates. Tessella does not yet draw any k-uniform tiling, so this chapter has no figure.',
      ],
      fieldNote:
        'In 1977 Branko Grünbaum and G. C. Shephard listed the twenty 2-uniform tilings in their Mathematics Magazine article “Tilings by regular polygons”.',
      proofBoundary: {
        proved:
          'Exact model: Lean covers only the eleven 1-uniform specifications, proving for each that every vertex is equivalent to every other under its symmetries.',
        open:
          'No k-uniform tiling with k ≥ 2 is modelled, and the counts 20, 61, 151 and 332 are taken from the literature. Runtime correspondence: not applicable, since nothing is drawn. Viewport verified: not applicable for the same reason.',
        leanLinks: [
          { label: 'Vertex transitivity of the triangle grid', path: SYMMETRY, theorem: 'triangular_vertex_transitive' },
          { label: 'Vertex transitivity of the snub hexagonal tiling', path: SYMMETRY, theorem: 'snubHexagonal_vertex_transitive' },
        ],
      },
    },
    {
      id: '2.6',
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
      proofBoundary: {
        proved:
          'Exact model: Lean proves that the equilateral triangle specification covers the plane with disjoint interiors. The isosceles and scalene variants are not in the exact model.',
        open:
          'The general triangle and quadrilateral argument, the pentagon and hexagon classifications, and the seven-side bound are not formalised. Runtime correspondence: the isosceles and scalene drawings are runtime-only, and the equilateral one shares the unproved floating-point step. Viewport verified: no.',
        leanLinks: [
          { label: 'Equilateral triangles fill the plane', path: GEOMETRY, theorem: 'triangular_polygons_tile_plane' },
        ],
      },
    },
    {
      id: '2.7',
      title: 'Curved surfaces',
      idea: 'A corner angle shortfall describes local positive curvature; a closed convex polyhedron has total angular defect 720°.',
      body: [
        'Three squares around one point make 270°, leaving a 90° angular defect. That shortfall describes local positive curvature; by itself it does not guarantee a closed solid. Arrange the same corner at all eight vertices and the squares make a cube. For every convex polyhedron, all the defects add to exactly 720°: the cube has eight of 90°, and the regular dodecahedron has twenty of 36°, since three pentagons meet at 324°.',
        'The same counting finds all five regular solids. Corners of three, four or five triangles, three squares, or three pentagons fall short of 360°. Six triangles, four squares or three hexagons reach exactly 360° and lie flat: those are the regular tilings of the plane, which in this sense are the next members of the same families.',
        'Go past 360° and the surface must ruffle. Seven flat equilateral triangles at a vertex make 420° and buckle. The hyperbolic plane resolves this: there triangles have angle sums below 180°, so seven equilateral triangles with angles of 360°/7 ≈ 51.43° fit around every vertex, and space spreads out faster than in flat geometry. There are infinitely many regular tilings of the hyperbolic plane, one for every pair p, q with 1/p + 1/q < 1/2.',
      ],
      fieldNote:
        'M. C. Escher’s Circle Limit woodcuts (1958–1960) were prompted by a hyperbolic tiling diagram in a paper by the geometer H. S. M. Coxeter.',
      proofBoundary: {
        proved:
          'Exact model: Lean models only the flat Euclidean plane. Within it, the eleven specifications are proved to have their stated vertex codes, and the square spec has 4.4.4.4 at every vertex.',
        open:
          'Spheres, polyhedra, angular defect and hyperbolic tilings are not formalised. Runtime correspondence: not applicable, since this chapter draws nothing. Viewport verified: not applicable for the same reason.',
        leanLinks: [
          { label: 'Every square-grid vertex is 4.4.4.4', path: VERTEX_CONFIG, theorem: 'square_vertex_configuration' },
        ],
      },
    },
    {
      id: '2.8',
      title: 'Tiles you can hold',
      upcomingNote: 'This chapter will turn printed and folded tiles into physical models you can arrange by hand.',
    },
  ],
};
