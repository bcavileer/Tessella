import type { BookPart } from '../types';

const PENROSE_COVERAGE = 'TessellaProofs/Penrose/Coverage.lean';
const AB_POLYGON = 'TessellaProofs/AmmannBeenker/Polygon.lean';
const AB_WINDOW = 'TessellaProofs/AmmannBeenker/Window.lean';
const AB_GEOMETRY = 'TessellaProofs/AmmannBeenker/Geometry.lean';

export const part3: BookPart = {
  number: 3,
  title: 'Order without repetition',
  intro: 'Some tilings are perfectly ordered yet never repeat. This part builds them two ways, by subdividing tiles and by slicing a higher-dimensional grid, then follows them into real quasicrystals and tiles that can carry out computations.',
  chapters: [
    {
      id: '3.1',
      title: "Pentagons don't fit",
      idea: 'Regular pentagons cannot tile the plane, but adding stars, boats and diamonds fills the gaps without ever repeating.',
      body: [
        'A regular pentagon has corners of 108°. Three around a point make 324° and leave a 36° sliver; four make 432° and overlap. More generally, neither an integer number of 108° corners nor 180° plus an integer number of those corners totals 360°, so even allowing a straight edge through a vertex cannot close a meeting that contains a pentagon corner. No arrangement of regular pentagons alone covers the plane; no periodic pattern can have their five-fold turn either.',
        'Roger Penrose’s first tiling, called P1, keeps the pentagons and fills the gaps with three more shapes: a five-pointed star, a “boat” that is three-fifths of a star, and a thin rhombus called a diamond. Every edge has the same length. Laid down by his rules the shapes cover the plane, and no slide carries the whole pattern onto itself.',
        'The figure shows a P1 patch. Raise the detail level to redraw a finer patch with smaller pentagons, stars, boats and diamonds. The P1 substitution rule relates successive mathematical levels by a scale factor φ² ≈ 2.618; the control does not track a particular visible tile as it subdivides.',
      ],
      figure: {
        caption: 'Penrose’s P1 tiling: pentagons with stars, boats and diamonds in the gaps. Raise the detail level to redraw a finer patch.',
        tiling: 'penrose',
        patternParams: { penroseType: 'P1', iterations: 3 },
        colorScheme: 'earth',
        controls: ['iterations'],
      },
      fieldNote:
        'In Harmonices Mundi (1619) Johannes Kepler drew a patch of pentagons, decagons and five-pointed stars, the “Aa” tiling, and noted that it would not repeat in the ordinary way.',
      proofBoundary: {
        proved:
          'Exact model: in exact fifth-root-of-unity coordinates, Lean proves that P1 deflation multiplies by φ⁻² and that every outline the renderer uses has the common P1 edge length.',
        open:
          'Lean does not prove that the P1 shapes cover the plane, that they cannot repeat, or Penrose’s matching rules. Runtime correspondence: a successful P1 export is proved to render exactly the planned exact outlines within the 64-bit integer range. Viewport verified: no, the frame is not checked for coverage.',
        leanLinks: [
          { label: 'P1 deflation scales by φ⁻²', path: 'TessellaProofs/Penrose/P1.lean', theorem: 'deflation_toComplex' },
          { label: 'P1 outlines share one edge length', path: 'TessellaProofs/Penrose/P1.lean', theorem: 'outline_edge_normSq' },
          { label: 'P1 export renders exact outlines', path: 'TessellaProofs/Runtime/P1.lean', theorem: 'p1_export_renders_exact_outlines' },
        ],
      },
    },
    {
      id: '3.2',
      title: 'Growing by subdivision',
      idea: 'A substitution rule cuts each tile into smaller copies of the same shapes, and repeating it builds a Penrose tiling.',
      body: [
        'Cut the thick Penrose rhombus, with angles 72° and 108°, along its long diagonal and you get two triangles; cut the thin rhombus, 36° and 144°, along its short diagonal and you get two more. A fixed rule cuts each such half-rhombus into smaller half-rhombi of both kinds, each smaller by a factor of φ = (1 + √5)/2 ≈ 1.618.',
        'Apply the rule again and again. After each step the tiles are a factor φ smaller, and the ratio of thick to thin tiles approaches φ itself; in the finished tiling every large region has thick and thin tiles in that proportion. A periodic tiling would have the rational ratio of the tile counts in its repeating cell, so a Penrose tiling cannot be periodic.',
        'The figure starts at detail level 4. Raise the detail control to redraw a finer patch with smaller rhombi; it does not track individual tiles between levels. Then switch the Penrose type to P2: a related subdivision rule, with different cuts, produces kites and darts instead of rhombi.',
      ],
      figure: {
        caption: 'Raise the detail level to redraw smaller tiles, then compare the rhombi with the kites and darts.',
        tiling: 'penrose',
        patternParams: { penroseType: 'P3', iterations: 4 },
        colorScheme: 'rainbow',
        controls: ['penroseType', 'iterations'],
      },
      fieldNote:
        'Martin Gardner introduced Penrose tilings to readers of Scientific American in his January 1977 Mathematical Games column.',
      proofBoundary: {
        proved:
          'Exact model: for the rhombus subdivision, Lean proves that every finite level covers its starting triangle with interiors that do not overlap, and that the version pruned to a viewing box still covers the part of the triangle inside the box.',
        open:
          'Lean does not prove the φ limit of tile counts, aperiodicity or the matching rules. Runtime correspondence: when input validation succeeds and each generated level stays within the checked size limit, P3 output equals the rendering of its recursively Float-box-pruned halves; pruning is not proved to select the complete exact tiling. Viewport verified: no.',
        leanLinks: [
          { label: 'Rhombus levels cover the seed', path: PENROSE_COVERAGE, theorem: 'p3_finite_levels_cover' },
          { label: 'Rhombus patches do not overlap', path: PENROSE_COVERAGE, theorem: 'p3_finite_patch_disjoint' },
          { label: 'Rhombus export matches', path: 'TessellaProofs/Runtime/P3.lean', theorem: 'penroseP3Floats_eq_renderPruned' },
        ],
      },
    },
    {
      id: '3.3',
      title: 'Kites, darts, rhombi and matching rules',
      idea: 'Penrose tiles need rules about how edges meet; without them the same shapes would happily tile periodically.',
      body: [
        'The kite has angles 72°, 72°, 72° and 144°. The dart has 36°, 72°, 36° and a reflex 216°. Put a kite and a dart together along their short edges and they form a rhombus with angles 72° and 108°, and rhombi tile periodically. The shapes alone do not force anything.',
        'Penrose’s fix is to mark the corners, for example by colouring each vertex one of two colours, and to allow two tiles to meet only where the colours agree. Under those rules the kite and dart can no longer form a rhombus, and every tiling the rules allow is non-periodic. The thick and thin rhombi of P3 carry similar markings.',
        'The figure shows kites and darts at a coarse level so each shape is large. Switch to P3 and back: the two tile sets are different, but each can be cut and reassembled into the other, so the patterns they make correspond one to one.',
      ],
      figure: {
        caption: 'Kites and darts at a coarse detail level. Switch to the rhombus set and back to compare the two families.',
        tiling: 'penrose',
        patternParams: { penroseType: 'P2', iterations: 3 },
        colorScheme: 'pastel',
        zoomLevel: 1.5,
        controls: ['penroseType'],
      },
      fieldNote:
        'The names kite and dart are John Conway’s. Gardner’s 1977 column reported many of Conway’s results about the tiles, including counts of the seven possible vertex neighbourhoods.',
      proofBoundary: {
        proved:
          'Exact model: Lean proves that one kite-and-dart subdivision step covers each kite and dart half-tile, and that finite kite-and-dart patches have disjoint interiors.',
        open:
          'The matching rules, and the fact that they force non-periodicity, are not formalised. Runtime correspondence: after input validation, and when each generated level stays within the checked size limit, P2 output equals the rendering of recursively Float-box-pruned halves; this does not prove that pruning selects the complete exact tiling. Viewport verified: no.',
        leanLinks: [
          { label: 'One kite step covers the kite', path: PENROSE_COVERAGE, theorem: 'p2_kite_covers' },
          { label: 'One dart step covers the dart', path: PENROSE_COVERAGE, theorem: 'p2_dart_covers' },
          { label: 'Kite-and-dart patches do not overlap', path: PENROSE_COVERAGE, theorem: 'p2_finite_patch_disjoint' },
          { label: 'Valid P2 output matches pruned rendering', path: 'TessellaProofs/Runtime/P2.lean', theorem: 'penroseP2Checked_eq_renderPruned' },
        ],
      },
    },
    {
      id: '3.4',
      title: 'Slicing a higher-dimensional grid',
      idea: 'An aperiodic tiling can be cut from a periodic grid in four dimensions and projected flat onto the page.',
      body: [
        'Start with the four-dimensional integer grid: every point (n₀, n₁, n₂, n₃) with whole-number coordinates. Map each point to the plane by n₀ + n₁ζ + n₂ζ² + n₃ζ³, where ζ is the unit step at 45°. That map alone would smear the grid densely across the page, so it is paired with a second, hidden map that uses ζ³ in place of ζ.',
        'Keep only the points whose hidden image lands inside a fixed regular octagon, the window. Their page images are the vertices of the Ammann–Beenker tiling, and joining neighbours gives squares and 45° rhombi with unit edges. Nothing about the four-dimensional grid is irregular; the aperiodicity comes entirely from slicing it at an irrational angle.',
        'The figure uses that cut-and-project construction. The construction control switches to the multigrid method, which draws four families of parallel lines and places a tile at each crossing. Both methods build tilings of the same squares and rhombi; Tessella proves results about each separately.',
      ],
      figure: {
        caption: 'Ammann–Beenker by cut and project. Switch construction to multigrid: same squares and rhombi, a different recipe.',
        tiling: 'ammann-beenker',
        patternParams: { ammannConstruction: 'cut-and-project', phasonX: 0, phasonY: 0 },
        colorScheme: 'forest',
        controls: ['ammannConstruction'],
      },
      fieldNote:
        'In 1981 Nicolaas de Bruijn showed that Penrose tilings arise both from five families of parallel lines and from projecting a five-dimensional grid.',
      proofBoundary: {
        proved:
          'Exact model: Lean proves that the accepted cut-and-project tiles cover the plane with disjoint interiors for every exact Zeta8 shift. Slider coordinates encode integer coefficients scaled by 1/10000; for nonsingular shifts, acceptance is exactly membership of the hidden image in the open window.',
        open:
          'Lean does not prove that the two constructions give the same tiling. Runtime correspondence: on success, cut-and-project export renders exactly the accepted faces in the computed integer query box; this does not prove that the Float query contains every tile needed by the viewport. The multigrid theorem covers rendering generated tiles, not Float grid selection. Viewport verified: no.',
        leanLinks: [
          { label: 'Accepted tiles fill the plane', path: AB_POLYGON, theorem: 'accepted_faces_polygons_tile_plane' },
          { label: 'Nonsingular acceptance is window interior membership', path: AB_GEOMETRY, theorem: 'accepted_iff_mem_interior' },
          { label: 'Cut-and-project export matches', path: 'TessellaProofs/Runtime/AmmannBeenkerWindow.lean', theorem: 'native_renders_accepted_faces' },
          { label: 'Multigrid export matches', path: 'TessellaProofs/Runtime/AmmannBeenker.lean', theorem: 'native_renders_generated_tiles' },
        ],
      },
    },
    {
      id: '3.5',
      title: 'Phasons',
      idea: 'Sliding the cut-and-project window rearranges a few tiles at a time while every patch of the old tiling still recurs.',
      body: [
        'The window of chapter 3.4 can be moved. Shift it slightly in the hidden plane and most lattice points stay inside, but a few near its edge drop out while others come in. On the page this appears as phason flips: three tiles that fill a small hexagon are swapped for three tiles that fill the same hexagon a different way.',
        'Use the two phason sliders in the figure. Move one a small step and look for the small patches that change; most of the picture stays fixed. Drag it further and the flips accumulate until large regions differ, but every finite patch of the new tiling also appears somewhere in the old one.',
        'Every slider position gives a valid tiling. Shifting the window by the hidden image of a lattice vector gives the same tiling, slid. Combining slides of the page with shifts of the window gives a four-dimensional torus of parameters: a typical point on it determines exactly one tiling, while points where the window boundary passes through a lattice image can correspond to more than one.',
      ],
      figure: {
        caption: 'Move one phason slider a small step and look for the few tiles that flip.',
        tiling: 'ammann-beenker',
        patternParams: { ammannConstruction: 'cut-and-project', phasonX: 0, phasonY: 0 },
        colorScheme: 'ocean',
        controls: ['phasonX', 'phasonY'],
      },
      fieldNote:
        'In physical quasicrystals, phason flips are local hops of atoms between nearby sites, and they show up as diffuse scattering around the sharp diffraction peaks.',
      proofBoundary: {
        proved:
          'Exact model: Lean proves that the accepted tiles cover the plane with disjoint interiors for every exactly represented window shift, and that no window margin is zero for any integer slider position, so the sliders never land on a boundary case.',
        open:
          'The torus of parameters and recurrence of patches are not formalised. Runtime correspondence: when export succeeds, the native path emits accepted faces in its computed integer query box; Float viewport-query completeness and coordinate accuracy are not proved. Viewport verified: no.',
        leanLinks: [
          { label: 'Every shift tiles the plane', path: AB_POLYGON, theorem: 'accepted_faces_polygons_tile_plane' },
          { label: 'Slider positions avoid the boundary', path: AB_WINDOW, theorem: 'slider_margins_nonsingular' },
          { label: 'Successful exports render accepted faces in the query box', path: 'TessellaProofs/Runtime/AmmannBeenkerWindow.lean', theorem: 'native_renders_accepted_faces' },
        ],
      },
    },
    {
      id: '3.6',
      title: 'The silver ratio',
      idea: 'The Ammann–Beenker tiling is governed by the silver ratio 1 + √2, much as Penrose tilings are governed by φ.',
      body: [
        'A regular octagon with unit sides is exactly 1 + √2 wide between opposite sides. That number, the silver ratio δ ≈ 2.414, satisfies δ² = 2δ + 1, just as φ satisfies φ² = φ + 1. Its continued fraction is 2 + 1/(2 + 1/(2 + …)), all twos, where φ’s is all ones.',
        'The ratios of consecutive Pell numbers, 1, 2, 5, 12, 29, 70, 169, approach δ, as ratios of Fibonacci numbers approach φ. Each Pell number is twice the previous one plus the one before that, which is the rule δ² = 2δ + 1 written for whole numbers.',
        'In the tiling, δ is the inflation factor: grouping tiles in the right way yields a tiling of the same squares and rhombi scaled up by δ. The proportion of tiles is irrational too: in a large region there are about √2 rhombi for every square. Move the phason slider in the figure and that proportion stays put while the local arrangement changes.',
      ],
      figure: {
        caption: 'Count squares and rhombi in a large region: about √2 rhombi per square, wherever the phason slider sits.',
        tiling: 'ammann-beenker',
        patternParams: { ammannConstruction: 'cut-and-project', phasonX: 5000, phasonY: 0 },
        colorScheme: 'monochrome',
        zoomLevel: 0.75,
        controls: ['phasonX'],
      },
      fieldNote:
        'Robert Ammann found this tiling in the 1970s, and in 1982 Frans Beenker independently described it with the algebraic cut-and-project method.',
      proofBoundary: {
        proved:
          'Exact model: Lean proves that the eighth root of unity used for edge directions is primitive and that every Ammann–Beenker tile has unit edges and positive area.',
        open:
          'Inflation by δ and the √2 tile frequency are not formalised. Runtime correspondence: on successful export, the window path renders accepted faces in its computed integer query box; Float viewport-query completeness and output accuracy are not proved. Viewport verified: no.',
        leanLinks: [
          { label: 'ζ₈ is a primitive eighth root', path: 'TessellaProofs/AmmannBeenker/Zeta8.lean', theorem: 'zeta8_isPrimitiveRoot' },
          { label: 'Tiles have unit edges', path: 'TessellaProofs/AmmannBeenker/Zeta8.lean', theorem: 'ammannTile_unit_edges_and_pos_area' },
          { label: 'Successful exports render accepted faces in the query box', path: 'TessellaProofs/Runtime/AmmannBeenkerWindow.lean', theorem: 'native_renders_accepted_faces' },
        ],
      },
    },
    {
      id: '3.7',
      title: 'Hearing a pattern',
      upcomingNote: 'This chapter will turn a strip of tiles into sound so you can hear order that never repeats.',
    },
    {
      id: '3.8',
      title: 'Quasicrystals',
      idea: 'Some solids order their atoms like a Penrose tiling: sharply ordered, never periodic, with symmetry no periodic crystal can have.',
      body: [
        'X-ray and electron diffraction turn the arrangement of atoms into a pattern of spots. A periodic crystal gives sharp spots on a regular lattice, and by the crystallographic restriction its rotational symmetry can only be of order 1, 2, 3, 4 or 6. For seventy years every crystal studied fitted that rule.',
        'In 1982 Dan Shechtman found sharp spots with ten-fold symmetry in a rapidly cooled alloy of aluminium and manganese. Sharp spots meant long-range order; ten-fold symmetry meant the order could not be periodic. The Penrose tiling supplied the model: its diffraction pattern is a starburst of sharp peaks with ten-fold symmetry.',
        'The figure is a finer rhombus tiling. Every rhombus edge runs in one of only five directions across the whole picture. The edge directions alone do not make diffraction sharp; that comes from the precise quasiperiodic placement of the tiles, the order the subdivision rule builds in. Thermodynamically stable quasicrystals, such as alloys of holmium, magnesium and zinc, have since been grown as large single grains.',
      ],
      figure: {
        caption: 'A fine Penrose rhombus tiling. Every rhombus edge points in one of five directions, all across the picture.',
        tiling: 'penrose',
        patternParams: { penroseType: 'P3', iterations: 5 },
        colorScheme: 'monochrome',
        controls: ['iterations'],
      },
      fieldNote:
        'In 1992 the International Union of Crystallography redefined a crystal by its sharp diffraction rather than by periodicity; Shechtman received the Nobel Prize in Chemistry in 2011.',
      proofBoundary: {
        proved:
          'Exact model: Lean proves that each finite level of the rhombus subdivision covers its seed triangle, and that the version pruned to a viewing box covers the part of the triangle inside the box.',
        open:
          'Diffraction, edge directions across the patch and anything about physical materials are outside the Lean model. Runtime correspondence: when validation succeeds and every generated level stays within the checked size limit, P3 output equals the rendering of recursively Float-box-pruned halves; the pruning is not proved to select the complete exact tiling. Viewport verified: no.',
        leanLinks: [
          { label: 'Pruned levels cover triangle within box', path: PENROSE_COVERAGE, theorem: 'p3_pruned_finite_levels_cover' },
          { label: 'Checked rhombus export matches', path: 'TessellaProofs/Runtime/P3.lean', theorem: 'penroseP3Checked_eq_renderPruned' },
        ],
      },
    },
    {
      id: '3.9',
      title: 'One tile is enough',
      upcomingNote: 'This chapter will show how the hat, used with reflected copies, forces a tiling that never repeats, then compare it with the reflection-free Spectre.',
    },
    {
      id: '3.10',
      title: 'Tiles that compute',
      idea: 'Square tiles with coloured edges can simulate any computer, so whether they tile the plane cannot be decided in general.',
      body: [
        'A Wang tile is a unit square with a colour on each edge. Copies may only be translated, not rotated or reflected, and touching edges must have matching colours. Hao Wang conjectured in 1961 that every set that tiles the plane also has a periodic tiling. Under that conjecture, two searches run in parallel: one looks for a repeating cell; the other looks for a finite square that cannot be tiled. Compactness makes the second search find such a square whenever no plane tiling exists, so one search would always finish.',
        'Robert Berger disproved the conjecture in 1966. From any Turing machine he built a finite set of Wang tiles that tiles the plane exactly when the machine never halts, so no algorithm can decide tiling in general. The proof needed, and Berger exhibited, an aperiodic set: 20,426 tiles that tile the plane but never periodically.',
        'The sets then shrank: Raphael Robinson reached 56 tiles in 1971, Jarkko Kari 14 and Karel Culik 13. In 2015 Emmanuel Jeandel and Michaël Rao found a set of 11 tiles with 4 colours and proved that no aperiodic Wang set is smaller. Tessella draws no Wang tiles yet, so there is no figure here.',
      ],
      fieldNote:
        'In 2010 Nick Owens and Susan Stepney ran Conway’s Game of Life on Penrose rhombus tilings, a different way that tiles can carry computation.',
      proofBoundary: {
        proved:
          'Exact model: nothing here is formalised; Wang tiles, Turing machines and undecidability are outside the Lean model.',
        open:
          'Every result here is cited from the literature. Runtime correspondence: not applicable, since Tessella does not generate Wang tilings. Viewport verified: not applicable for the same reason.',
      },
    },
  ],
};
