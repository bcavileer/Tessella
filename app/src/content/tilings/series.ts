import type { Series } from '../types';
import { aperiodic } from './aperiodic/book';
import { periodic } from './periodic/book';

export const tilings: Series = {
  title: 'Tilings & Discrete Geometry',
  description: 'Periodic plane symmetries, uniform tilings, and aperiodic order.',
  books: { periodic, aperiodic },
};
