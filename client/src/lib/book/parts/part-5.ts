import type { BookPart } from '../types';

const GEOMETRY = 'TessellaProofs/Periodic/TilingsGeometry.lean';
const TRUNCATED_SQUARE = 'TessellaProofs/Periodic/TruncatedSquareCover.lean';
const ZETA8 = 'TessellaProofs/AmmannBeenker/Zeta8.lean';

export const part5: BookPart = {
  number: 5,
  title: 'Proof and mystery',
  intro: 'How do we know a tiling claim is true? This part explains what a proof checker guarantees, separates what Tessella has proved from what it only draws, and ends with tiling questions nobody has answered yet.',
  chapters: [
    {
      id: '5.1',
      title: 'What a proof checker does',
      idea: 'A proof checker accepts a theorem only when every step reduces to a small set of rules it can check mechanically.',
      body: [
        'Tessella’s proofs are written in Lean. A Lean proof is a precise object, and a small program called the kernel checks that it really proves the stated claim, one inference at a time. Tactics such as simp or linarith help write proofs quickly, but they only produce candidates; nothing is accepted until the kernel has checked it.',
        'Take the statement that square tiles cover the plane. In Lean it reads: for every point p there are integers i and j with p in square (i, j), and any two different squares have disjoint interiors. The kernel guarantees that this sentence follows from the definitions. It cannot guarantee that the definitions say what a reader means by “square” or “cover”, so those definitions have to be read by people.',
        'What remains to trust is short: the kernel, three standard axioms used throughout Mathlib (propositional extensionality, the axiom of choice and quotient soundness), and the match between definition and intent. Lean’s #print axioms command lists exactly which axioms a theorem depends on, so a reader can check that list for any result Tessella cites.',
      ],
      fieldNote:
        'Lean was started by Leonardo de Moura in 2013. Its library Mathlib is written by hundreds of contributors and every addition is checked by the same kernel.',
      proofBoundary: {
        proved:
          'Exact model: the linked theorem states, in the form described above, that the unit squares cover the plane with disjoint interiors, and the Lean kernel has checked it.',
        open:
          'No proof can certify that a definition matches its informal meaning; that check stays with readers. Runtime correspondence and Viewport verified are separate claims about running code and the visible frame, and are not established by an exact-model theorem.',
        leanLinks: [
          { label: 'Squares tile the plane', path: GEOMETRY, theorem: 'square_polygons_tile_plane' },
        ],
      },
    },
    {
      id: '5.2',
      title: 'What Tessella has proved',
      idea: 'Each claim in this book sits at one of three levels: exact model, runtime correspondence or viewport verified.',
      body: [
        'The first level is the exact model: a mathematical description of a tiling, with theorems about it. For the ten fixed periodic models other than truncated square, Lean proves plane coverage with disjoint interiors, the stated vertex configuration, vertex transitivity and a point-group representation. The truncated-square model is treated separately: its exact-real polygon family covers the plane across the slider interval, but its parametric vertex configurations are not proved. For the kite-and-dart and rhombus Penrose tilings, every finite subdivision level covers its seed without overlap; P1 has proved scaling and edge lengths only. Every exactly represented Ammann–Beenker window shift gives a plane tiling.',
        'The second level is runtime correspondence: a proof about what the code Tessella actually runs. For P2 and P3, when input validation succeeds and each generated level meets the size bound, Lean equates the output with the rendering of recursively Float-box-pruned halves; it does not prove that Float pruning selects the complete exact tiling. P1 has checked outlines and coordinate bounds, not substitution or patch validity. Successful Ammann–Beenker cut-and-project exports render accepted faces in a computed integer query box; the multigrid theorem covers rendering generated tiles, not Float grid selection. Periodic proofs cover input and window guards, not equivalence to the exact model.',
        'The third level, viewport verified, would mean that the whole frame is covered exactly once: no gaps and no overlaps. No tiling in Tessella reaches it yet. The figure shows an exact-real truncated-square family. Its slider cuts corners off a square grid; at 0% the tiles are ordinary squares, and at 100% they are regular octagons with small squares between them. Lean proves every exact-real level in between also tiles the plane, but does not prove that the browser’s Float path matches that family.',
      ],
      figure: {
        caption: 'Drag the truncation level: every exact-real position tiles the plane; the runtime Float path is not proved equivalent.',
        tiling: 'truncated-square',
        patternParams: { truncationLevel: 0.5 },
        colorScheme: 'ocean',
        controls: ['truncationLevel'],
      },
      fieldNote:
        'Each finished chapter of this book ends with a proof boundary like the one below, naming the level each claim reaches and linking to the Lean source.',
      proofBoundary: {
        proved:
          'Exact model: Lean proves that the exact-real truncation family covers the plane with disjoint interiors for every level from 0% to 100%, with ordinary squares at zero. This does not establish parametric vertex configurations.',
        open:
          'Runtime correspondence: periodic proofs cover input checks, not equality between the Float output and exact model. The runtime also falls back to square cells below truncation 1e-9; that branch is not proved equivalent to the exact-real family. Viewport verified: no rendered frame has a proof of complete coverage without overlap.',
        leanLinks: [
          { label: 'Every slider level tiles the plane', path: TRUNCATED_SQUARE, theorem: 'closed_slider_tilePolygons_tile_plane' },
          { label: 'Regular 4.8.8 polygons tile', path: GEOMETRY, theorem: 'truncatedSquare_polygons_tile_plane' },
        ],
      },
    },
    {
      id: '5.3',
      title: 'Exact numbers',
      idea: 'The exact Ammann–Beenker model uses integer combinations of roots of unity for tile corners, even though runtime selection and drawing use floating point.',
      body: [
        'Computers usually store numbers in binary floating point, which cannot represent √2, or even 0.1, exactly. In JavaScript 0.1 + 0.2 equals 0.30000000000000004. For a picture that error is invisible; for a proof that two corners coincide, it is fatal.',
        'Every corner of an Ammann–Beenker tile has the form a + bζ + cζ² + dζ³, where ζ is the unit step at 45° and a, b, c, d are integers. Because ζ⁴ = −1, sums and products of such numbers stay in the same form with integer coefficients, and two corners are equal exactly when their four integers are equal. √2 is simply ζ − ζ³.',
        'The mathematical tiles use those exact numbers, and Lean proves their edges have length exactly 1 and their area is positive. The figure uses multigrid: its runtime selects grid intersections with floating-point calculations, a step not proved to select the complete exact family. Once tiles are generated, their coordinates are converted to floating point for drawing.',
      ],
      figure: {
        caption: 'Each tile has exact four-integer corner coordinates; multigrid selection and screen drawing also use floating point.',
        tiling: 'ammann-beenker',
        patternParams: { ammannConstruction: 'multigrid', phasonX: 0, phasonY: 0 },
        colorScheme: 'rainbow',
        zoomLevel: 1.25,
        controls: ['ammannConstruction'],
      },
      fieldNote:
        'Penrose tilings get the same treatment with ζ the unit step at 36°, where the golden ratio φ = 1 + ζ² + ζ⁸ appears as an exact combination of powers of ζ.',
      proofBoundary: {
        proved:
          'Exact model: Lean proves that ζ is a primitive eighth root of unity, that integer multiplication is preserved by the complex interpretation, that equal complex values have equal integer coordinates, and that each Ammann–Beenker tile has unit edges and positive area.',
        open:
          'Float multigrid grid selection is not proved complete or equivalent to the exact tiling, and final coordinates have no proved accuracy bound. Runtime correspondence: a successful multigrid export renders the tiles it generated; this does not prove that selection found every tile. Viewport verified: no.',
        leanLinks: [
          { label: 'ζ is a primitive eighth root', path: ZETA8, theorem: 'zeta8_isPrimitiveRoot' },
          { label: 'Integer multiplication matches complex multiplication', path: ZETA8, theorem: 'toComplex_mul' },
          { label: 'Equal values have equal integers', path: ZETA8, theorem: 'toComplex_injective' },
          { label: 'Exact tiles have unit edges', path: ZETA8, theorem: 'ammannTile_unit_edges_and_pos_area' },
          { label: 'Multigrid export renders generated tiles', path: 'TessellaProofs/Runtime/AmmannBeenker.lean', theorem: 'native_renders_generated_tiles' },
        ],
      },
    },
    {
      id: '5.4',
      title: 'Machine proofs in history',
      idea: 'Several famous theorems were settled only with computers, and proof checkers were later used to remove doubt about them.',
      body: [
        'In 1976 Kenneth Appel and Wolfgang Haken proved that four colours suffice for any map in the plane. Their proof reduced the problem to checking about 1,900 configurations by computer, and many mathematicians were uneasy about a proof no person could read. In 2005 Georges Gonthier and Benjamin Werner completed a proof of the theorem in the Coq proof checker.',
        'In 1611 Johannes Kepler conjectured that no packing of equal spheres is denser than the familiar pyramid of oranges, which fills π/√18 ≈ 74.05% of space. Thomas Hales announced a computer-assisted proof in 1998; after years of review the referees said they were 99% certain. Hales then led the Flyspeck project, which completed a formal proof in the HOL Light and Isabelle checkers in 2014.',
        'Tiling has its own example. In 2017 Michaël Rao announced a computer-assisted proof that the fifteen known families of convex pentagons that tile the plane are the only ones. In 2022 a Lean project led by Johan Commelin finished checking a central theorem of Peter Scholze’s condensed mathematics, which Scholze himself had asked to be verified.',
      ],
      fieldNote:
        'Hales’s Flyspeck team published its formal proof of the Kepler conjecture in Forum of Mathematics, Pi in 2017, with Hales and more than twenty co-authors.',
      proofBoundary: {
        proved:
          'Exact model: none of these historical theorems is part of Tessella’s Lean development; they are cited, not re-proved here.',
        open:
          'The four colour theorem, Kepler’s conjecture and the pentagon classification remain outside Tessella’s proofs. Runtime correspondence: not applicable, as nothing here is generated. Viewport verified: not applicable for the same reason.',
      },
    },
    {
      id: '5.5',
      title: 'Still unsolved',
      idea: 'Simple-sounding questions about tiles remain open, and some of Tessella’s own claims still await proof.',
      body: [
        'Given one ordinary polygon, is there an algorithm that always decides whether copies tile the plane? For finite sets of edge-matched Wang squares, Berger proved the tiling problem undecidable; those unit squares carry colours on their edges and can only be translated. That result does not settle the single-polygon question, which remains open. A different one-tile question has been settled. Every tiling by copies of the 2023 hat is non-periodic, although those tilings need reflected copies of the hat; its relative, the Spectre, forces non-periodic tilings using unreflected copies alone.',
        'Heesch’s problem asks how many rings of copies can surround a shape that does not tile the plane. A shape that tiles can be surrounded forever; the record for a shape that cannot stands at six complete rings, reported by Bojan Bašić in a paper published in 2021. Whether every finite number is possible, or there is a largest, is open.',
        'Tessella has its own list. The matching rules and aperiodicity of Penrose tilings, the classification of the seventeen wallpaper groups, the crystallographic restriction, and a proof that any visible frame is completely covered all remain unformalised. Each is a definite, checkable target rather than a matter of opinion.',
      ],
      fieldNote:
        'The hat was found by David Smith, a retired print technician, and its aperiodicity proved with Joseph Samuel Myers, Craig Kaplan and Chaim Goodman-Strauss.',
      proofBoundary: {
        proved:
          'Exact model: nothing in the list above is formalised in Tessella; the open questions about single tiles and Heesch numbers are open for everyone.',
        open:
          'Penrose matching rules and aperiodicity, wallpaper and frieze group classification, and the crystallographic restriction are all unproved in Lean here. Runtime correspondence is missing for periodic tilings beyond input checks. Viewport verified: no tiling yet.',
      },
    },
  ],
};
