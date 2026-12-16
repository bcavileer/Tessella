import type { Chapter } from '../../../types';
import { NOBEL_SHECHTMAN_2011, SHECHTMAN_1984 } from '@/content/references';

export const whyOnly234And6: Chapter = {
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
  sources: [SHECHTMAN_1984, NOBEL_SHECHTMAN_2011],
  proofBoundary: {
    proved:
      'Exact model: the crystallographic restriction is not proved in Lean. For the Penrose kite-and-dart construction, Lean proves that the finite subdivision levels cover the seed region without overlaps.',
    open:
      'Lean does not prove the trace argument, Penrose matching rules or aperiodicity. Runtime correspondence: when input validation succeeds and every generated level stays within the checked size limit, P2 output equals the rendering of its recursively Float-box-pruned halves; Lean does not prove that pruning selects the complete exact tiling.',
    leanLinks: [
      { label: 'Kite-and-dart levels cover the seed', path: 'Tessella/Proofs/Tilings/Penrose/Substitution/Coverage.lean', theorem: 'p2_finite_levels_cover' },
      { label: 'Valid P2 output matches pruned rendering', path: 'Tessella/Proofs/Runtime/Penrose/P2.lean', theorem: 'penroseP2Checked_eq_renderPruned' },
    ],
  },
};
