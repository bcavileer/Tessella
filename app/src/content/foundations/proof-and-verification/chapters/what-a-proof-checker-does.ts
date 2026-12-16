import type { Chapter } from '../../../types';
import { LEAN_DESCRIPTION_2015, MATHLIB_2020 } from '@/content/references';

export const whatAProofCheckerDoes: Chapter = {
  title: 'What a proof checker does',
  idea: 'A proof checker accepts a theorem only when every step reduces to a small set of rules it can check mechanically.',
  body: [
    'A Lean proof is a precise object, and a small program called the kernel checks that it really proves the stated claim, one inference at a time. Tactics such as simp or linarith help write proofs quickly, but they only produce candidates; nothing is accepted until the kernel has checked it.',
    'Take the statement that square tiles cover the plane. In Lean it reads: for every point p there are integers i and j with p in square (i, j), and any two different squares have disjoint interiors. The kernel guarantees that this sentence follows from the definitions. It cannot guarantee that the definitions say what a reader means by “square” or “cover”, so those definitions have to be read by people.',
    'What remains to trust is short: the kernel, three standard axioms used throughout Mathlib (propositional extensionality, the axiom of choice and quotient soundness), and the match between definition and intent. Lean’s #print axioms command lists exactly which axioms a theorem depends on, so readers can inspect that list for any theorem.',
  ],
  fieldNote:
    'Lean was started by Leonardo de Moura in 2013. Its library Mathlib is written by hundreds of contributors and every addition is checked by the same kernel.',
  sources: [LEAN_DESCRIPTION_2015, MATHLIB_2020],
  proofBoundary: {
    proved:
      'Exact model: the linked theorem states, in the form described above, that the unit squares cover the plane with disjoint interiors, and the Lean kernel has checked it.',
    open:
      'No proof can certify that a definition matches its informal meaning; that check stays with readers. Runtime correspondence is a separate claim about running code and is not established by an exact-model theorem.',
    leanLinks: [
      { label: 'Squares tile the plane', path: 'Tessella/Proofs/Tilings/Periodic/Geometry.lean', theorem: 'square_polygons_tile_plane' },
    ],
  },
};
