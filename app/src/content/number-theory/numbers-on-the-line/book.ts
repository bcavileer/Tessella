import type { Book } from '../../types';
import { fractionsAndIrrationalPositions } from './chapters/fractions-and-irrational-positions';

export const numbersOnTheLine: Book = {
  title: 'Numbers on the Line',
  description: 'A visual introduction to rational and irrational values.',
  msc: { primary: '11J72', secondary: ['11A05'] },
  leanRoots: [],
  parts: {
    'the-number-line': {
      title: 'The number line',
      intro: 'Fractions can be placed between any two distinct values; some exact positions are not fractions.',
      chapters: {
        'fractions-and-irrational-positions': fractionsAndIrrationalPositions,
      },
    },
  },
};
