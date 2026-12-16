import type { Chapter } from '../../../types';
import { GARDNER_PENROSE_1977 } from '@/content/references';

export const kitesDartsRhombiAndMatchingRules: Chapter = {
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
  sources: [GARDNER_PENROSE_1977],
  proofBoundary: {
    proved:
      'Exact model: Lean proves that one kite-and-dart subdivision step covers each kite and dart half-tile, and that finite kite-and-dart patches have disjoint interiors.',
    open:
      'The matching rules, and the fact that they force non-periodicity, are not formalised. Runtime correspondence: after input validation, and when each generated level stays within the checked size limit, P2 output equals the rendering of recursively Float-box-pruned halves; this does not prove that pruning selects the complete exact tiling.',
    leanLinks: [
      { label: 'One kite step covers the kite', path: 'Tessella/Proofs/Tilings/Penrose/Substitution/Coverage.lean', theorem: 'p2_kite_covers' },
      { label: 'One dart step covers the dart', path: 'Tessella/Proofs/Tilings/Penrose/Substitution/Coverage.lean', theorem: 'p2_dart_covers' },
      { label: 'Kite-and-dart patches do not overlap', path: 'Tessella/Proofs/Tilings/Penrose/Substitution/Coverage.lean', theorem: 'p2_finite_patch_disjoint' },
      { label: 'Valid P2 output matches pruned rendering', path: 'Tessella/Proofs/Runtime/Penrose/P2.lean', theorem: 'penroseP2Checked_eq_renderPruned' },
    ],
  },
};
