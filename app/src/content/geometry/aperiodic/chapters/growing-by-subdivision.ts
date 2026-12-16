import type { Chapter } from '../../../types';
import { GARDNER_PENROSE_1977 } from '@/content/references';

export const growingBySubdivision: Chapter = {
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
  sources: [GARDNER_PENROSE_1977],
  proofBoundary: {
    proved:
      'Exact model: for the rhombus subdivision, Lean proves that every finite level covers its starting triangle with interiors that do not overlap, and that the version pruned to a viewing box still covers the part of the triangle inside the box.',
    open:
      'Lean does not prove the φ limit of tile counts, aperiodicity or the matching rules. Runtime correspondence: when input validation succeeds and each generated level stays within the checked size limit, P3 output equals the rendering of its recursively Float-box-pruned halves; pruning is not proved to select the complete exact tiling.',
    leanLinks: [
      { label: 'Rhombus levels cover the seed', path: 'Tessella/Proofs/Tilings/Penrose/Substitution/Coverage.lean', theorem: 'p3_finite_levels_cover' },
      { label: 'Rhombus patches do not overlap', path: 'Tessella/Proofs/Tilings/Penrose/Substitution/Coverage.lean', theorem: 'p3_finite_patch_disjoint' },
      { label: 'Rhombus export matches', path: 'Tessella/Proofs/Runtime/Penrose/P3.lean', theorem: 'penroseP3Floats_eq_renderPruned' },
    ],
  },
};
