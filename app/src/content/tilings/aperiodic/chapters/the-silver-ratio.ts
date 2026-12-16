import type { Chapter } from '../../../types';
import { BEENKER_1982 } from '@/content/references';

export const theSilverRatio: Chapter = {
  title: 'The silver ratio',
  idea: 'The Ammann–Beenker tiling is governed by the silver ratio 1 + √2, much as Penrose tilings are governed by φ.',
  body: [
    'A regular octagon with unit sides is exactly 1 + √2 wide between opposite sides. That number, the silver ratio δ ≈ 2.414, satisfies δ² = 2δ + 1, just as φ satisfies φ² = φ + 1. Its continued fraction is 2 + 1/(2 + 1/(2 + …)), all twos, where φ’s is all ones.',
    'The ratios of consecutive Pell numbers, 1, 2, 5, 12, 29, 70, 169, approach δ, as ratios of Fibonacci numbers approach φ. Each Pell number is twice the previous one plus the one before that, which is the rule δ² = 2δ + 1 written for whole numbers.',
    'In the tiling, δ is the inflation factor: grouping tiles in the right way yields a tiling of the same squares and rhombi scaled up by δ. The proportion of tiles is irrational too: in a large region there are about √2 rhombi for every square. Move the phason slider in the figure and that proportion stays put while the local arrangement changes.',
  ],
  figure: {
    caption: 'Count squares and rhombi in a large region: about √2 rhombi per square, wherever the phason slider sits.',
    tiling: 'ammann-beenker',
    patternParams: { ammannConstruction: 'cut-and-project', phasonX: 5000, phasonY: 0 },
    colorScheme: 'monochrome',
    zoomLevel: 0.75,
    controls: ['phasonX'],
  },
  fieldNote:
    'Robert Ammann found this tiling in the 1970s, and in 1982 Frans Beenker independently described it with the algebraic cut-and-project method.',
  sources: [BEENKER_1982],
  proofBoundary: {
    proved:
      'Exact model: Lean proves that the eighth root of unity used for edge directions is primitive and that every Ammann–Beenker tile has unit edges and positive area.',
    open:
      'Inflation by δ and the √2 tile frequency are not formalised. Runtime correspondence: on successful export, the window path renders accepted faces in its computed integer query box; Float viewport-query completeness and output accuracy are not proved.',
    leanLinks: [
      { label: 'ζ₈ is a primitive eighth root', path: 'Tessella/Proofs/Core/Algebra/Zeta8.lean', theorem: 'zeta8_isPrimitiveRoot' },
      { label: 'Tiles have unit edges', path: 'Tessella/Proofs/Core/Algebra/Zeta8.lean', theorem: 'ammannTile_unit_edges_and_pos_area' },
      { label: 'Successful exports render accepted faces in the query box', path: 'Tessella/Proofs/Runtime/AmmannBeenker/Window.lean', theorem: 'native_renders_accepted_faces' },
    ],
  },
};
