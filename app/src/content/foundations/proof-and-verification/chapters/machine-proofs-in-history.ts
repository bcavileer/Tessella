import type { Chapter } from '../../../types';
import {
  APPEL_HAKEN_1977,
  FLYSPECK_2017,
  GONTHIER_2008,
  HALES_2005,
  LIQUID_TENSOR_EXPERIMENT_2023,
  RAO_PENTAGONS_2017,
} from '@/content/references';

export const machineProofsInHistory: Chapter = {
  title: 'Machine proofs in history',
  idea: 'Several famous theorems were settled only with computers, and proof checkers were later used to remove doubt about them.',
  body: [
    'In 1976 Kenneth Appel and Wolfgang Haken proved that four colours suffice for any map in the plane. Their proof reduced the problem to checking about 1,900 configurations by computer, and many mathematicians were uneasy about a proof no person could read. In 2005 Georges Gonthier and Benjamin Werner completed a proof of the theorem in the Coq proof checker.',
    'In 1611 Johannes Kepler conjectured that no packing of equal spheres is denser than the familiar pyramid of oranges, which fills π/√18 ≈ 74.05% of space. Thomas Hales announced a computer-assisted proof in 1998; after years of review the referees said they were 99% certain. Hales then led the Flyspeck project, which completed a formal proof in the HOL Light and Isabelle checkers in 2014.',
    'Tiling has its own example. In 2017 Michaël Rao announced a computer-assisted proof that the fifteen known families of convex pentagons that tile the plane are the only ones. In 2022 a Lean project led by Johan Commelin finished checking a central theorem of Peter Scholze’s condensed mathematics, which Scholze himself had asked to be verified.',
  ],
  fieldNote:
    'Hales’s Flyspeck team published its formal proof of the Kepler conjecture in Forum of Mathematics, Pi in 2017, with Hales and more than twenty co-authors.',
  sources: [APPEL_HAKEN_1977, GONTHIER_2008, HALES_2005, FLYSPECK_2017, RAO_PENTAGONS_2017, LIQUID_TENSOR_EXPERIMENT_2023],
  proofBoundary: {
    proved:
      'Exact model: the cited four-colour, Kepler and pentagon-classification theorems are not among the Lean results linked here.',
    open:
      'These historical theorems are outside the exact-model results discussed here. Runtime correspondence: not applicable; this chapter describes no generated tilings.',
  },
};
