import type { Chapter } from '../../../types';
import { KEPLER_DE_NIVE_1611 } from '@/content/references';

export const clockTurns: Chapter = {
  title: 'Clock turns',
  idea: 'The order of a turn is the fewest repeats needed to make a whole number of full circles. In a tiling that repeats in two independent directions, a nontrivial turn that preserves the tiling can have order 2, 3, 4 or 6.',
  body: [
    'In the honeycomb of regular hexagons, stand at the centre of one hexagon and turn by 60°. Each of the six neighbours moves into the place of the next one, so the honeycomb returns to itself. Six such turns make a full circle, so this centre is a point of order 6, the most a periodic tiling can have.',
    'Other points have smaller orders. Where three hexagons meet, turns of 120° and 240° cycle them in opposite directions. Each turn has order 3: repeat it three times to make one full circle or two. At the midpoint of an edge between two hexagons, the half turn, 180°, swaps them and has order 2. The honeycomb has rotation centres of all three orders.',
    'The figure starts at 30°, where the hexagons have flat tops. Turn the control to 60° and they stand on a corner again, looking just as they did at 0°; at 90° they are flat-topped once more. Orientation alone repeats every 60°, and that matches the largest order of rotation the honeycomb allows.',
  ],
  figure: {
    caption: 'Turn the honeycomb in steps of 60° and the hexagons return to the same orientation; at 30° their tops are flat.',
    tiling: 'hexagonal',
    patternParams: { hexOrientation: 'pointy' },
    rotation: 30,
    colorScheme: 'ocean',
    controls: ['rotation'],
  },
  fieldNote:
    'In 1611 Johannes Kepler wrote a short essay, De Nive Sexangula, asking why every snowflake has six corners; the honeycomb was one of his examples of six-fold order.',
  sources: [KEPLER_DE_NIVE_1611],
  proofBoundary: {
    proved:
      'Exact model: in plain terms, Lean checks that each of the hexagonal tiling’s twelve turns and flips, paired with a slide where needed, carries it exactly onto itself. Precisely, Lean proves that the hexagonal specification has a faithful linear representation of the twelve-element dihedral group D6 in which every element, including the 60° turn, is the linear part of a checked tiling symmetry, and that every vertex looks like every other vertex.',
    open:
      'The separate rotation centres of order 3 and 2 are standard facts that Lean does not state. Runtime correspondence: the browser draws the same specification in floating point, and only the input guards on that step are proved.',
    leanLinks: [
      { label: 'Hexagonal point group D6', path: 'Tessella/Proofs/Tilings/Periodic/PointGroup.lean', theorem: 'hexagonal_point_group_action' },
      { label: 'Every hexagonal vertex is alike', path: 'Tessella/Proofs/Tilings/Periodic/Symmetry.lean', theorem: 'hexagonal_vertex_transitive' },
    ],
  },
};
