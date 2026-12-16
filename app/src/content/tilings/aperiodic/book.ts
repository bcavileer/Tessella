import type { Book } from '../../types';
import { tilingWorkbench } from '../instruments';
import { pentagonsDontFit } from './chapters/pentagons-dont-fit';
import { growingBySubdivision } from './chapters/growing-by-subdivision';
import { kitesDartsRhombiAndMatchingRules } from './chapters/kites-darts-rhombi-and-matching-rules';
import { oneTileIsEnough } from './chapters/one-tile-is-enough';
import { slicingAHigherDimensionalGrid } from './chapters/slicing-a-higher-dimensional-grid';
import { phasons } from './chapters/phasons';
import { theSilverRatio } from './chapters/the-silver-ratio';
import { exactNumbers } from './chapters/exact-numbers';
import { hearingAPattern } from './chapters/hearing-a-pattern';
import { quasicrystals } from './chapters/quasicrystals';
import { tilesThatCompute } from './chapters/tiles-that-compute';
import { stillUnsolved } from './chapters/still-unsolved';

export const aperiodic: Book = {
  title: 'Aperiodic Order',
  description: 'Penrose P1–P3, Ammann–Beenker, cut-and-project windows, substitution, phason flips, and aperiodic monotiles.',
  msc: { primary: '52C23', secondary: ['11R18', '03D35', '68V20'] },
  leanRoots: ['Tessella/Proofs/Tilings/Penrose/*', 'Tessella/Proofs/Tilings/AmmannBeenker/*'],
  instruments: { workbench: tilingWorkbench },
  parts: {
    'subdivision-and-matching-rules': {
      title: 'Subdivision and matching rules',
      intro: 'Regular pentagons leave awkward gaps in the flat plane, yet adding a handful of shapes and local edge rules fills the plane with order that never repeats.',
      chapters: {
        'pentagons-dont-fit': pentagonsDontFit,
        'growing-by-subdivision': growingBySubdivision,
        'kites-darts-rhombi-and-matching-rules': kitesDartsRhombiAndMatchingRules,
        'one-tile-is-enough': oneTileIsEnough,
      },
    },
    'cut-and-project-and-quasicrystals': {
      title: 'Cut-and-project and quasicrystals',
      intro: 'Slicing a periodic lattice in four or five dimensions at an irrational angle produces an aperiodic tiling on the page—complete with phason flips, exact algebraic coordinates, and sharp diffraction peaks seen in real quasicrystals.',
      chapters: {
        'slicing-a-higher-dimensional-grid': slicingAHigherDimensionalGrid,
        'phasons': phasons,
        'the-silver-ratio': theSilverRatio,
        'exact-numbers': exactNumbers,
        'hearing-a-pattern': hearingAPattern,
        'quasicrystals': quasicrystals,
      },
    },
    'computation-and-open-questions': {
      title: 'Computation and open questions',
      intro: 'Local matching rules are rich enough to simulate any computer, making the general tiling problem undecidable—while surprisingly basic questions about single tiles remain open.',
      chapters: {
        'tiles-that-compute': tilesThatCompute,
        'still-unsolved': stillUnsolved,
      },
    },
  },
};
