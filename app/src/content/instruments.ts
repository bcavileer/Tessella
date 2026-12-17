import type { BookInstrument, InstrumentSlug } from './types';
import { tilingWorkbench } from './geometry/instruments';

export const INSTRUMENTS: Record<InstrumentSlug, BookInstrument> = {
  'tiling-workbench': tilingWorkbench,
  'e8-explorer': {
    title: 'Explore E8 in a plane',
    description:
      'In the E8 explorer, 240 points from the eight-dimensional arrangement are projected onto a plane. They appear in eight rings of 30, making one of the arrangement’s symmetries visible.',
  },
  '600-cell-sections': {
    title: '600-cell sections',
    description:
      'Rotate a three-dimensional hyperplane section through the four-dimensional 600-cell and compare exact simplex-aligned directions.',
  },
};
