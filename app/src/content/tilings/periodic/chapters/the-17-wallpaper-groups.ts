import type { Chapter } from '../../../types';
import { GRUNBAUM_SHEPHARD_BOOK_1987, POLYA_1924 } from '@/content/references';

export const the17WallpaperGroups: Chapter = {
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
  sources: [POLYA_1924, GRUNBAUM_SHEPHARD_BOOK_1987],
  proofBoundary: {
    proved:
      'Exact model: Lean proves a point-group action for each of the eleven periodic specifications: D4 for the three square-lattice tilings, D6 for six hexagonal-lattice tilings, D2 for the elongated triangular tiling and C6 for the snub hexagonal tiling.',
    open:
      'The classification into seventeen groups is not formalised, and Lean does not prove these point groups are complete, so the wallpaper-group names above are standard identifications rather than theorems. Runtime correspondence: drawing uses the same specifications in floating point without a coverage proof.',
    leanLinks: [
      { label: 'Rhombitrihexagonal point group D6', path: 'Tessella/Proofs/Tilings/Periodic/PointGroup.lean', theorem: 'rhombitrihexagonal_point_group_action' },
      { label: 'Snub hexagonal rotation group C6', path: 'Tessella/Proofs/Tilings/Periodic/PointGroup.lean', theorem: 'snubHexagonal_point_group_action' },
      { label: 'Symmetries form a faithful group', path: 'Tessella/Proofs/Tilings/Periodic/Symmetry.lean', theorem: 'generatedSymmetryRepresentation_injective' },
    ],
  },
};
