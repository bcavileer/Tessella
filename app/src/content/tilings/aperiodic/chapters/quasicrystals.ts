import type { Chapter } from '../../../types';
import {
  IUCR_CRYSTAL_DEFINITION_1992,
  MACKAY_PENROSE_1982,
  NOBEL_SHECHTMAN_2011,
  SHECHTMAN_1984,
} from '@/content/references';

export const quasicrystals: Chapter = {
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
  sources: [SHECHTMAN_1984, MACKAY_PENROSE_1982, IUCR_CRYSTAL_DEFINITION_1992, NOBEL_SHECHTMAN_2011],
  proofBoundary: {
    proved:
      'Exact model: Lean proves that each finite level of the rhombus subdivision covers its seed triangle, and that the version pruned to a viewing box covers the part of the triangle inside the box.',
    open:
      'Diffraction, edge directions across the patch and anything about physical materials are outside the Lean model. Runtime correspondence: when validation succeeds and every generated level stays within the checked size limit, P3 output equals the rendering of recursively Float-box-pruned halves; the pruning is not proved to select the complete exact tiling.',
    leanLinks: [
      { label: 'Pruned levels cover triangle within box', path: 'Tessella/Proofs/Tilings/Penrose/Substitution/Coverage.lean', theorem: 'p3_pruned_finite_levels_cover' },
      { label: 'Checked rhombus export matches', path: 'Tessella/Proofs/Runtime/Penrose/P3.lean', theorem: 'penroseP3Checked_eq_renderPruned' },
    ],
  },
};
