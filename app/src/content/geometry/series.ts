import type { Series } from '../types';
import { e8 } from './e8/book';
import { aperiodic } from './aperiodic/book';
import { periodic } from './periodic/book';

export const geometry: Series = {
  title: 'Geometry',
  description: 'Tilings, lattices, and spatial symmetries, from periodic plane patterns to higher-dimensional projections.',
  mscPrefixes: ['51', '52', '53'],
  books: { periodic, aperiodic, e8 },
};
