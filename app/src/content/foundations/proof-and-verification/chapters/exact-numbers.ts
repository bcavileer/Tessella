import type { Chapter } from '../../../types';
import { BEENKER_1982 } from '@/content/references';

export const exactNumbers: Chapter = {
  title: 'Exact numbers',
  idea: 'The exact Ammann–Beenker model uses integer combinations of roots of unity for tile corners, even though runtime selection and drawing use floating point.',
  body: [
    'Computers usually store numbers in binary floating point, which cannot represent $\\sqrt{2}$, or even $0.1$, exactly. In JavaScript $0.1+0.2=0.30000000000000004$. For a picture that error is invisible; for a proof that two corners coincide, it is fatal.',
    'Every corner of an Ammann–Beenker tile has the form $a+b\\zeta+c\\zeta^2+d\\zeta^3$, where $\\zeta$ is the unit step at 45° and $a,b,c,d$ are integers [@BEENKER_1982]. Because $\\zeta^4=-1$, sums and products of such numbers stay in the same form with integer coefficients, and two corners are equal exactly when their four integers are equal. The relation $\\sqrt{2}=\\zeta-\\zeta^3$ makes the diagonal length exact.',
    'The mathematical tiles use those exact numbers, and Lean proves their edges have length exactly 1 and their area is positive. The figure uses multigrid: its runtime selects grid intersections with floating-point calculations, a step not proved to select the complete exact family. Once tiles are generated, their coordinates are converted to floating point for drawing. [[aperiodic/the-silver-ratio|The silver ratio]] is another exact quantity built from these same roots of unity.',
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
    'Penrose tilings get the same treatment with $\\zeta$ the unit step at 36°, where the golden ratio $\\varphi=1+\\zeta^2+\\zeta^8$ appears as an exact combination of powers of $\\zeta$.',
  sources: [BEENKER_1982],
  proofBoundary: {
    proved:
      'Exact model: Lean proves that ζ is a primitive eighth root of unity, that integer multiplication is preserved by the complex interpretation, that equal complex values have equal integer coordinates, and that each Ammann–Beenker tile has unit edges and positive area.',
    open:
      'Float multigrid grid selection is not proved complete or equivalent to the exact tiling, and final coordinates have no proved accuracy bound. Runtime correspondence: a successful multigrid export renders the tiles it generated; this does not prove that selection found every tile.',
    leanLinks: [
      { label: 'ζ is a primitive eighth root', path: 'Tessella/Proofs/Core/Algebra/Zeta8.lean', theorem: 'zeta8_isPrimitiveRoot' },
      { label: 'Integer multiplication matches complex multiplication', path: 'Tessella/Proofs/Core/Algebra/Zeta8.lean', theorem: 'toComplex_mul' },
      { label: 'Equal values have equal integers', path: 'Tessella/Proofs/Core/Algebra/Zeta8.lean', theorem: 'toComplex_injective' },
      { label: 'Exact tiles have unit edges', path: 'Tessella/Proofs/Core/Algebra/Zeta8.lean', theorem: 'ammannTile_unit_edges_and_pos_area' },
      { label: 'Multigrid export renders generated tiles', path: 'Tessella/Proofs/Runtime/AmmannBeenker/Multigrid.lean', theorem: 'native_renders_generated_tiles' },
    ],
  },
};
