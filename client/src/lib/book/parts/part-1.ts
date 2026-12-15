import type { BookPart } from '../types';

const SYMMETRY = 'TessellaProofs/Periodic/Symmetry.lean';
const POINT_GROUP = 'TessellaProofs/Periodic/PointGroup.lean';
const CHIRALITY = 'TessellaProofs/Periodic/Chirality.lean';

export const part1: BookPart = {
  number: 1,
  title: 'Symmetry',
  intro: 'A symmetry is a turn, mirror flip or slide that carries a pattern exactly onto itself. This part counts those moves in strips and in the plane, and explains why a tiling that repeats in two independent directions allows nontrivial turns of order 2, 3, 4 or 6.',
  chapters: [
    {
      id: '1.1',
      title: 'Moves that change nothing',
      idea: 'A symmetry of a tiling is a rigid motion that carries every tile exactly onto another tile.',
      body: [
        'Pick up an infinite square grid, slide it one tile to the right, and set it down. Every square now sits exactly where a square sat before, so nobody returning to the room could tell that anything moved. That slide is a symmetry. So is a slide of one tile upward, and so is any combination of the two: three right and five down is still a move that changes nothing.',
        'Slides are not the only such moves. Turn the grid a quarter turn, 90°, about the centre of any square and the rows become columns while the picture stays the same. Reflect it across a line through the middles of a row of squares and again nothing changes. A turn of 45° fails: the edges that ran across the page now run diagonally, and no square lands on a square.',
        'The figure is a square grid with a rotation control. At 0°, 90°, 180° and 270° the pattern you see is the same grid, perhaps slid sideways because the turn happens about the middle of the picture rather than the middle of a square. Every other angle shows a grid whose edges cross the frame at a slant, which is how you can tell that angle is not a symmetry.',
        'Symmetries combine: do one, then another, and the result is again a symmetry. Each can be undone by another symmetry. Those two facts make the symmetries of a tiling a group, and the rest of this part reads tilings through their groups.',
      ],
      figure: {
        caption: 'Turn the square grid. At multiples of 90° it lands on a copy of itself; at 45° the edges run diagonally.',
        tiling: 'square',
        rotation: 0,
        colorScheme: 'monochrome',
        zoomLevel: 1.5,
        controls: ['rotation'],
      },
      fieldNote:
        'Hermann Weyl’s 1952 lectures, published as the book Symmetry, define symmetry in exactly this way: an operation that leaves a configuration unchanged.',
      proofBoundary: {
        proved:
          'Exact model: in plain terms, Lean checks that every repeating slide of the eleven periodic tilings, and each of the square tiling’s eight turns and flips, paired with a slide where needed, carries the tiling exactly onto itself. Precisely, Lean proves that every lattice translation of each of the eleven periodic specifications is a tiling symmetry, and that the square specification has a faithful linear representation of the eight-element dihedral group D4 in which every element is the linear part of a checked tiling symmetry.',
        open:
          'Lean does not prove that D4 and the lattice translations are all of the square grid’s symmetries. Runtime correspondence: the drawn grid comes from the same exact specification through a floating-point transform, and the proof does not cover that rounding. Viewport verified: no; nobody has proved that the pixels in this frame show every tile without gaps.',
        leanLinks: [
          { label: 'Lattice translations are symmetries', path: SYMMETRY, theorem: 'latticeTranslation_isTilingSymmetry' },
          { label: 'Square point group D4', path: POINT_GROUP, theorem: 'square_point_group_action' },
        ],
      },
    },
    {
      id: '1.2',
      title: 'Clock turns',
      idea: 'The order of a turn is the fewest repeats needed to make a whole number of full circles. In a tiling that repeats in two independent directions, a nontrivial turn that preserves the tiling can have order 2, 3, 4 or 6.',
      body: [
        'In the honeycomb of regular hexagons, stand at the centre of one hexagon and turn by 60°. Each of the six neighbours moves into the place of the next one, so the honeycomb returns to itself. Six such turns make a full circle, so this centre is a point of order 6, the most a periodic tiling can have.',
        'Other points have smaller orders. Where three hexagons meet, turns of 120° and 240° cycle them in opposite directions. Each turn has order 3: repeat it three times to make one full circle or two. At the midpoint of an edge between two hexagons, the half turn, 180°, swaps them and has order 2. The honeycomb has rotation centres of all three orders.',
        'The figure starts at 30°, where the hexagons have flat tops. Turn the control to 60° and they stand on a corner again, looking just as they did at 0°; at 90° they are flat-topped once more. Orientation alone repeats every 60°, and that matches the largest order of rotation the honeycomb allows.',
      ],
      figure: {
        caption: 'Turn the honeycomb in steps of 60° and the hexagons return to the same orientation; at 30° their tops are flat.',
        tiling: 'hexagonal',
        patternParams: { hexOrientation: 'pointy' },
        rotation: 30,
        colorScheme: 'ocean',
        controls: ['rotation'],
      },
      fieldNote:
        'In 1611 Johannes Kepler wrote a short essay, De Nive Sexangula, asking why every snowflake has six corners; the honeycomb was one of his examples of six-fold order.',
      proofBoundary: {
        proved:
          'Exact model: in plain terms, Lean checks that each of the hexagonal tiling’s twelve turns and flips, paired with a slide where needed, carries it exactly onto itself. Precisely, Lean proves that the hexagonal specification has a faithful linear representation of the twelve-element dihedral group D6 in which every element, including the 60° turn, is the linear part of a checked tiling symmetry, and that every vertex looks like every other vertex.',
        open:
          'The separate rotation centres of order 3 and 2 are standard facts that Lean does not state. Runtime correspondence: the browser draws the same specification in floating point, and only the input guards on that step are proved. Viewport verified: no, the visible frame is not checked for complete coverage.',
        leanLinks: [
          { label: 'Hexagonal point group D6', path: POINT_GROUP, theorem: 'hexagonal_point_group_action' },
          { label: 'Every hexagonal vertex is alike', path: SYMMETRY, theorem: 'hexagonal_vertex_transitive' },
        ],
      },
    },
    {
      id: '1.3',
      title: 'Border patterns',
      idea: 'A border pattern repeats along one line, and only seven kinds of symmetry are possible for it.',
      body: [
        'Run a motif along a ribbon and you get a frieze: a pattern that repeats in one direction only. The slide along the ribbon is always a symmetry. What varies is whatever else the frieze allows: a mirror across the ribbon, mirrors at right angles to it, half turns about points on its centre line, or a glide that slides half a step and reflects across the centre line.',
        'Working through every way those extra motions can combine gives exactly seven frieze groups. A row of footprints, left, right, left, has a glide but no mirror. A row of letter Ds facing right has only the mirror along the ribbon. A row of Hs has the lot: both mirrors and half turns.',
        'The elongated triangular tiling, in the figure, is built from bands. A band of squares alternates with a band of triangles pointing alternately up and down, and each band on its own is a frieze. Stacking the bands fills the plane, and the slide from one band of squares to the next is a second, independent direction of repetition.',
        'Turn the figure by 180°. The bands run the same way and the triangles still alternate, just as after a half turn about a centre of the tiling; the figure turns about the middle of the frame, so the pattern may also appear slid. A turn of 90° sets the bands upright, and 60° tilts them, and no symmetry of this tiling has either orientation.',
      ],
      figure: {
        caption: 'Each band of squares or triangles is a frieze. A half turn returns the same bands; a quarter turn stands them upright.',
        tiling: 'elongated-triangular',
        rotation: 0,
        colorScheme: 'earth',
        controls: ['rotation'],
      },
      fieldNote:
        'The meander, or Greek key, is one of the oldest bands in Greek ornament; it is a single frieze repeated around vases, cornices and floors.',
      proofBoundary: {
        proved:
          'Exact model: in plain terms, Lean checks that the elongated triangular tiling’s half turn and two mirror flips, each paired with a slide where needed, carry it exactly onto itself. Precisely, Lean proves that the elongated triangular specification has a faithful linear representation of the four-element group D2 in which the half turn and both mirror directions are each the linear part of a checked tiling symmetry, and that its lattice has a centred rectangular basis.',
        open:
          'The count of seven frieze groups is the standard classification and is not formalised here. Runtime correspondence: the drawn bands come from the exact specification by an unproved floating-point transform. Viewport verified: no tiling is checked pixel by pixel in the visible frame.',
        leanLinks: [
          { label: 'Elongated triangular point group D2', path: POINT_GROUP, theorem: 'elongatedTriangular_point_group_action' },
          { label: 'Centred rectangular lattice', path: POINT_GROUP, theorem: 'elongatedTriangular_centered_rectangular_basis' },
        ],
      },
    },
    {
      id: '1.4',
      title: 'The 17 wallpaper groups',
      idea: 'Every pattern that repeats in two directions has one of exactly seventeen symmetry groups.',
      body: [
        'A wallpaper pattern repeats in two independent directions. Its symmetry group always contains a lattice of slides, and on top of those it can add rotations of order 2, 3, 4 or 6, mirrors and glides. The combinations that fit together consistently are limited: there are exactly seventeen, no more.',
        'Crystallographers name them with short codes. The square grid has group p4m: quarter turns and mirrors in four directions. The honeycomb, the triangle grid and most of the uniform tilings share p6m, the richest group, with sixfold turns and mirrors in six directions. The snub square tiling has p4g: it has quarter turns and mirrors, but no mirror passes through a fourfold rotation centre. The snub hexagonal tiling has p6, turns but no mirrors at all.',
        'Use the figure to compare. It opens on the rhombitrihexagonal tiling, with hexagons, squares and triangles, and its group is p6m. Switch the tiling and look for the turns and mirrors that survive: the elongated triangular tiling keeps only half turns and two mirror directions, the group called cmm.',
      ],
      figure: {
        caption: 'Switch tilings and compare their symmetry: the rhombitrihexagonal tiling has p6m, the richest of the seventeen groups.',
        tiling: 'rhombitrihexagonal',
        colorScheme: 'forest',
        controls: ['tiling', 'rotation'],
      },
      fieldNote:
        'Evgraf Fedorov proved in 1891 that there are seventeen plane groups; George Pólya’s 1924 paper drew one example of each, and M. C. Escher later studied those drawings.',
      proofBoundary: {
        proved:
          'Exact model: Lean proves a point-group action for each of the eleven periodic specifications: D4 for the three square-lattice tilings, D6 for six hexagonal-lattice tilings, D2 for the elongated triangular tiling and C6 for the snub hexagonal tiling.',
        open:
          'The classification into seventeen groups is not formalised, and Lean does not prove these point groups are complete, so the wallpaper-group names above are standard identifications rather than theorems. Runtime correspondence: drawing uses the same specifications in floating point without a coverage proof. Viewport verified: not attempted for any tiling.',
        leanLinks: [
          { label: 'Rhombitrihexagonal point group D6', path: POINT_GROUP, theorem: 'rhombitrihexagonal_point_group_action' },
          { label: 'Snub hexagonal rotation group C6', path: POINT_GROUP, theorem: 'snubHexagonal_point_group_action' },
          { label: 'Symmetries form a faithful group', path: SYMMETRY, theorem: 'generatedSymmetryRepresentation_injective' },
        ],
      },
    },
    {
      id: '1.5',
      title: 'Mirror images',
      idea: 'A chiral tiling has no symmetry that reverses handedness, neither a mirror nor a glide, so it comes in left- and right-handed forms.',
      body: [
        'The snub hexagonal tiling has one hexagon at each vertex, surrounded by four triangles: vertex code 3.3.3.3.6. Around each hexagon the triangles form a pinwheel that leans in one direction. A mirror would make the pinwheel lean the other way, so no reflection or glide reflection maps the tiling onto itself.',
        'The tiling therefore comes in two forms, each the mirror image of the other, and no rotation or slide can turn one into the other. Use the chirality control in the figure: switching from right to left flips the lean of every pinwheel while keeping the same tiles and the same 3.3.3.3.6 corners.',
        'The snub square tiling, 3.3.4.3.4, looks just as twisted but is not chiral: it has mirrors as well as a glide reflection. A glide slides half a step and reflects, reversing handedness; either motion carries the left form onto the right, so the two are the same tiling.',
      ],
      figure: {
        caption: 'Switch the snub hexagonal tiling between its right- and left-handed forms. Each pinwheel of triangles flips its lean.',
        tiling: 'snub-hexagonal',
        patternParams: { snubChirality: 'right' },
        colorScheme: 'sunset',
        zoomLevel: 1.25,
        controls: ['snubChirality'],
      },
      fieldNote:
        'In 1848 Louis Pasteur sorted crystals of a tartrate salt by hand into left- and right-handed forms, the first separation of mirror-image molecules.',
      proofBoundary: {
        proved:
          'Exact model: Lean proves that every symmetry of the snub hexagonal specification has a rotation as its linear part, so the tiling has no symmetry that reverses orientation; it also proves that the snub square glide is a tiling symmetry with no fixed point whose square is a lattice translation.',
        open:
          'The mirror-image form is drawn by the runtime, and Lean does not prove a separate chirality result for it. Runtime correspondence: the drawn tiles come from the exact specification through an unproved floating-point transform. Viewport verified: no, the frame is not checked for full coverage.',
        leanLinks: [
          { label: 'Snub hexagonal tiling is chiral', path: CHIRALITY, theorem: 'snubHexagonal_chiral' },
          { label: 'Snub square glide', path: POINT_GROUP, theorem: 'snubSquareGlide_isTilingSymmetry' },
          { label: 'The glide has no fixed point', path: POINT_GROUP, theorem: 'snubSquareGlide_no_fixed_point' },
          { label: 'Snub square point group includes reflections', path: POINT_GROUP, theorem: 'snubSquare_point_group_action' },
        ],
      },
    },
    {
      id: '1.6',
      title: 'Why only 2, 3, 4 and 6',
      idea: 'A pattern that repeats in two directions cannot have five-fold, seven-fold or higher rotational symmetry.',
      body: [
        'Suppose a rotation by angle θ preserves a tiling that repeats in two independent directions. It sends the tiling’s translation lattice to itself, so in lattice coordinates its matrix has integer entries and an integer trace. That trace is 2cos θ, so the only possibilities are −2, −1, 0, 1 and 2. Up to full turns, the angles are 0°, ±60°, ±90°, ±120° and 180°; −180° is the same turn as 180°. Their orders are 1, 6, 4, 3 and 2, respectively.',
        'That rules out order 5. For example, a 72° turn has order 5 and would give the non-integer trace (√5 − 1)/2. This is separate from the angle at a regular pentagon’s corner: at 108° each, three leave a 36° gap and four overlap. Regular pentagons alone cannot fill a vertex, but many non-regular pentagons tile the plane.',
        'Penrose tilings get around the restriction by giving up periodicity. The figure shows a Penrose kite-and-dart tiling built by repeated subdivision. Patches with five-fold symmetry appear again and again, but no nonzero slide carries the whole tiling onto itself, so there is no translation lattice for the trace argument.',
      ],
      figure: {
        caption: 'A kite-and-dart Penrose tiling. Five-fold patches recur everywhere, but no slide maps the whole pattern onto itself.',
        tiling: 'penrose',
        patternParams: { penroseType: 'P2', iterations: 5 },
        colorScheme: 'pastel',
        controls: ['iterations'],
      },
      fieldNote:
        'In 1982 Dan Shechtman saw ten-fold diffraction in a rapidly cooled aluminium–manganese alloy, symmetry the restriction forbids for periodic crystals; he received the 2011 Nobel Prize in Chemistry.',
      proofBoundary: {
        proved:
          'Exact model: the crystallographic restriction is not proved in Lean. For the Penrose kite-and-dart construction, Lean proves that the finite subdivision levels cover the seed region without overlaps.',
        open:
          'Lean does not prove the trace argument, Penrose matching rules or aperiodicity. Runtime correspondence: when input validation succeeds and every generated level stays within the checked size limit, P2 output equals the rendering of its recursively Float-box-pruned halves; Lean does not prove that pruning selects the complete exact tiling. Viewport verified: no.',
        leanLinks: [
          { label: 'Kite-and-dart levels cover the seed', path: 'TessellaProofs/Penrose/Coverage.lean', theorem: 'p2_finite_levels_cover' },
          { label: 'Valid P2 output matches pruned rendering', path: 'TessellaProofs/Runtime/P2.lean', theorem: 'penroseP2Checked_eq_renderPruned' },
        ],
      },
    },
    {
      id: '1.7',
      title: 'Symmetry in colour',
      idea: 'Colouring a tiling can remove symmetries, or turn them into motions that swap colours consistently.',
      body: [
        'Six equilateral triangles meet at each corner of the triangle grid, half pointing up and half pointing down. Without colour, a 60° turn about a corner is a symmetry: it carries each triangle onto its neighbour. In the figure, up-triangles and down-triangles have different colours, and that turn now sends every up-triangle to a down-triangle.',
        'Turn the figure to 60° and the colours trade places: whatever point the turn is about, every triangle that pointed up now points down. Turn to 120° and every upward triangle still points up and keeps its colour. The colouring keeps the 120° turns and loses the 60° turns as ordinary symmetries, but each 60° turn still swaps the two colours consistently everywhere. That is a colour symmetry.',
        'Try the colour scheme control too. Changing the palette changes the paint but not the rule: triangles are coloured by direction, so the 120° turns preserve colour whatever the palette. Colouring by direction is a choice Tessella makes, and a different rule would keep different symmetries.',
      ],
      figure: {
        caption: 'Up- and down-triangles take different colours. A 60° turn swaps them; a 120° turn keeps every colour.',
        tiling: 'triangular',
        patternParams: { triangleType: 'equilateral' },
        rotation: 0,
        colorScheme: 'pastel',
        zoomLevel: 1.5,
        controls: ['rotation', 'colorScheme'],
      },
      fieldNote:
        'M. C. Escher filled notebooks with periodic drawings in which each symmetry either kept every colour or permuted the colours in the same way everywhere.',
      proofBoundary: {
        proved:
          'Exact model: in plain terms, Lean checks that each of the triangular tiling’s twelve turns and flips, paired with a slide where needed, carries its uncoloured tiles exactly onto themselves. Precisely, Lean proves that the equilateral triangular specification has a faithful linear representation of the dihedral group D6 in which every element is the linear part of a checked tiling symmetry. Those symmetries act on uncoloured tiles.',
        open:
          'Colour is not part of the Lean model, so which turns keep or swap colours is not proved. Runtime correspondence: colours come from the runtime’s shape classes, and the drawn grid comes from the exact specification through an unproved floating-point step. Viewport verified: no, the frame is not checked for full coverage.',
        leanLinks: [
          { label: 'Triangular point group D6', path: POINT_GROUP, theorem: 'triangular_point_group_action' },
        ],
      },
    },
  ],
};
