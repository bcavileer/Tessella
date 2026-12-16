import type { Chapter } from '../../../types';

export const borderPatterns: Chapter = {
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
      'The count of seven frieze groups is the standard classification and is not formalised here. Runtime correspondence: the drawn bands come from the exact specification by an unproved floating-point transform.',
    leanLinks: [
      { label: 'Elongated triangular point group D2', path: 'Tessella/Proofs/Tilings/Periodic/PointGroup.lean', theorem: 'elongatedTriangular_point_group_action' },
      { label: 'Centred rectangular lattice', path: 'Tessella/Proofs/Tilings/Periodic/PointGroup.lean', theorem: 'elongatedTriangular_centered_rectangular_basis' },
    ],
  },
};
