import type { Chapter } from '../../../types';
import { KEPLER_HARMONICES_MUNDI } from '@/content/references';

export const pentagonsDontFit: Chapter = {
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
  sources: [KEPLER_HARMONICES_MUNDI],
  proofBoundary: {
    proved:
      'Exact model: in exact fifth-root-of-unity coordinates, Lean proves that P1 deflation multiplies by φ⁻² and that every outline the renderer uses has the common P1 edge length.',
    open:
      'Lean does not prove that the P1 shapes cover the plane, that they cannot repeat, or Penrose’s matching rules. Runtime correspondence: a successful P1 export is proved to render exactly the planned exact outlines within the 64-bit integer range.',
    leanLinks: [
      { label: 'P1 deflation scales by φ⁻²', path: 'Tessella/Proofs/Tilings/Penrose/P1/Bounds.lean', theorem: 'deflation_toComplex' },
      { label: 'P1 outlines share one edge length', path: 'Tessella/Proofs/Tilings/Penrose/P1/Bounds.lean', theorem: 'outline_edge_normSq' },
      { label: 'P1 export renders exact outlines', path: 'Tessella/Proofs/Runtime/Penrose/P1.lean', theorem: 'p1_export_renders_exact_outlines' },
    ],
  },
};
