import { lazy } from 'react';
import type { Chapter } from '../../../types';
import { WEYL_SYMMETRY_1952 } from '@/content/references';

const SquareGridSymmetry = lazy(() =>
  import('../instruments/square-grid-symmetry/instrument').then((module) => ({ default: module.SquareGridSymmetry })),
);

export const movesThatChangeNothing: Chapter = {
  title: 'Moves that change nothing',
  idea: 'A symmetry of a tiling is a rigid motion that carries every tile exactly onto another tile.',
  body: [
    'The dashed tracing sheet begins half a tile to the right, its corners hanging between the solid reference lines. Drag the sheet to a full tile and every line coincides again, even though the tracked square has moved into the next cell. Both slides preserve the shape of every tile, yet only whole-tile slides preserve the tiling.',
    'Switch to Turn. A quarter turn about the centre of a square interchanges rows and columns and lands the sheet back on itself. Leave the angle at 90° and drag the Pin up to the marked edge midpoint: the dashed edges still run horizontally and vertically, yet every moved corner now lands at a tile centre. Turn the arc handle to 45° and even the edge directions disagree. A symmetry needs both aligned directions and matching corners.',
    'Switch to Mirror and drag the mirror line across the rows. It produces a symmetry on a grid line—exchanging rows across the crease—and again halfway between grid lines, where each row folds onto itself while the corner mark on the tracked square flips over. Tilt the mirror to 45° or 135° and a diagonal crease through the corners also leaves the grid unchanged; between those axes or off those lines, the reflection misses.',
  ],
  instrument: { caption: 'When does the moved grid land on itself?', Component: SquareGridSymmetry },
  fieldNote:
    'Hermann Weyl’s Symmetry, published by Princeton University Press in 1952, treats symmetry in art and geometry. Here the object that stays unchanged is the whole grid, not the position of any one square.',
  sources: [WEYL_SYMMETRY_1952],
  proofBoundary: {
    proved:
      'Exact model: Lean proves that every lattice translation preserves the tiling. For the square grid it also certifies that each of the eight linear parts in D₄ (four turns, including the identity, and four reflections) is realized by a tiling symmetry, with a translation term where needed. This does not make an arbitrary pivot or mirror line a symmetry.',
    open:
      'The linked theorems do not classify all square-grid symmetries. Runtime correspondence: Lean does not check the instrument’s match test or SVG drawing.',
    leanLinks: [
      { label: 'Lattice translations are symmetries', path: 'Tessella/Proofs/Tilings/Periodic/Symmetry.lean', theorem: 'latticeTranslation_isTilingSymmetry' },
      { label: 'Square point group D4', path: 'Tessella/Proofs/Tilings/Periodic/PointGroup.lean', theorem: 'square_point_group_action' },
    ],
  },
};
