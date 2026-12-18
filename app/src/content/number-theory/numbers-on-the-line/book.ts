import type { Book } from '../../types';
import { missingByOne } from './chapters/missing-by-one';
import { noNextFraction } from './chapters/no-next-fraction';
import { noStepFitsTheDiagonal } from './chapters/no-step-fits-the-diagonal';
import { rationalNumbers } from './chapters/rational-numbers';
import { theDiagonalOfASquare } from './chapters/the-diagonal-of-a-square';

export const numbersOnTheLine: Book = {
  title: 'Numbers on the Line',
  description: 'Where fractions sit on the number line, and why some exact lengths are not fractions.',
  msc: { primary: '11J72', secondary: ['11A05'] },
  leanRoots: ['Tessella/Exact/NumberLine.lean', 'Tessella/Proofs/Core/NumberLine.lean'],
  parts: {
    'the-number-line': {
      title: 'The number line',
      intro: 'Which points on the line a whole number of equal steps can reach, and a length that no such step reaches.',
      chapters: {
        'rational-numbers': rationalNumbers,
        'no-next-fraction': noNextFraction,
        'the-diagonal-of-a-square': theDiagonalOfASquare,
        'missing-by-one': missingByOne,
        'no-step-fits-the-diagonal': noStepFitsTheDiagonal,
      },
    },
  },
};
