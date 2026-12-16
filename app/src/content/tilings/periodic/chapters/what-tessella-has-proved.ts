import type { Chapter } from '../../../types';

export const whatTessellaHasProved: Chapter = {
  title: 'What Tessella has proved',
  idea: 'Each claim in this book sits at one of two levels: exact model or runtime correspondence.',
  body: [
    'The first level is the exact model: a mathematical description of a tiling, with theorems about it. For the ten fixed periodic models other than truncated square, Lean proves plane coverage with disjoint interiors, the stated vertex configuration, vertex transitivity and a point-group representation. The truncated-square model is treated separately: its exact-real polygon family covers the plane across the slider interval, but its parametric vertex configurations are not proved. For the kite-and-dart and rhombus Penrose tilings, every finite subdivision level covers its seed without overlap; P1 has proved scaling and edge lengths only. Every exactly represented Ammann–Beenker window shift gives a plane tiling.',
    'The second level is runtime correspondence: a proof about what the code Tessella actually runs. For P2 and P3, when input validation succeeds and each generated level meets the size bound, Lean equates the output with the rendering of recursively Float-box-pruned halves; it does not prove that Float pruning selects the complete exact tiling. P1 has checked outlines and coordinate bounds, not substitution or patch validity. Successful Ammann–Beenker cut-and-project exports render accepted faces in a computed integer query box; the multigrid theorem covers rendering generated tiles, not Float grid selection. Periodic proofs cover input and window guards, not equivalence to the exact model.',
    'The figure shows an exact-real truncated-square family. Its slider cuts corners off a square grid; at 0% the tiles are ordinary squares, and at 100% they are regular octagons with small squares between them. Lean proves every exact-real level in between also tiles the plane, but does not prove that the browser’s Float path matches that family.',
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
      'Runtime correspondence: periodic proofs cover input checks, not equality between the Float output and exact model. The runtime also falls back to square cells below truncation 1e-9; that branch is not proved equivalent to the exact-real family.',
    leanLinks: [
      { label: 'Every slider level tiles the plane', path: 'Tessella/Proofs/Tilings/Periodic/TruncatedSquareCover.lean', theorem: 'closed_slider_tilePolygons_tile_plane' },
      { label: 'Regular 4.8.8 polygons tile', path: 'Tessella/Proofs/Tilings/Periodic/Geometry.lean', theorem: 'truncatedSquare_polygons_tile_plane' },
    ],
  },
};
