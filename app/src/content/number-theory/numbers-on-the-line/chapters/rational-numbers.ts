import { lazy } from 'react';
import type { Chapter } from '../../../types';
import { EUCLID_ELEMENTS_X } from '@/content/references';

const CommonStep = lazy(() =>
  import('../instruments/common-step/instrument').then((module) => ({ default: module.CommonStep })),
);

export const rationalNumbers: Chapter = {
  title: 'Rational numbers',
  idea: 'A rational number is a quotient of integers with a nonzero denominator; for a positive point, it is the ratio of steps to the point and steps to 1.',
  body: [
    'The line in the figure runs from 0 to 2, and a flag marks a point that has no name yet. The row of arcs is one step repeated, each copy starting at the mark where the last one ended. Drag the Stretch handle to lengthen or shorten every copy at once, and watch what happens at 1. For most lengths an arc jumps straight over 1, with one mark just short of it and the next just past it. Only certain lengths put a mark exactly on 1, and the row catches there: those steps cut 1 into equal pieces with nothing left over.',
    'Find the step that reaches 1 in three. It lands on 1, yet it jumps over the flag: two steps fall short and three go too far. Now shorten the step until four of them reach 1, so that each is a quarter. The third lands on the flag. Those two counts name the point, three over four, written $3/4$: the step goes into the flag’s distance from 0 exactly 3 times and into 1 exactly 4 times. A comparison of two whole-number counts like this is called a ratio, and a point that a ratio names is called a rational number.',
    'For positive points, a common step gives the ratio $p/q$ when $q$ steps reach 1 and $p$ reach the point. The picture only shows positive positions, but rational numbers also include zero, written $0/1$, and negative quotients, which lie to the left of 0. More generally, a rational number is $p/q$ with integers $p$ and $q$ and $q$ nonzero; the denominator can always be chosen positive. Keep shortening the step: with five, six or seven steps to 1 the flag is jumped over; with eight, the sixth step lands on it. At twelve, the ninth mark lands on it, so $6/8$ and $9/12$ name the same point as $3/4$. Reducing equivalent fractions gives the name with the fewest pieces.',
    'Now move the flag and look for a step that lands on its new position. Set it on 2 and the step that reaches 1 in one lands on it at the second step, so $2=2/1$. With ten steps to 1, the seventh mark is $7/10$, or 0.7. This instrument only samples positive positions from 0 to 2, with denominators at most 12; many rational points are not shown. Whether every real point has a rational name is a separate question, and the next chapters take it up.',
  ],
  instrument: {
    caption: 'Which steps land on both 1 and the flag?',
    Component: CommonStep,
  },
  fieldNote:
    'Euclid’s Elements opens its tenth book by calling two magnitudes commensurable when one and the same measure measures them both, that is, fits a whole number of times into each [@EUCLID_ELEMENTS_X]. The step in the figure is such a measure, and in those terms a rational number is a length commensurable with the length called 1.',
  sources: [EUCLID_ELEMENTS_X],
  proofBoundary: {
    proved:
      'Exact model: a positive real number is reached by a whole number of equal steps that also reach 1 exactly when it is a quotient of positive integers. The figure reads a generated table of evaluations from Lean definitions; the table itself is not a theorem.',
    open:
      'Runtime correspondence: the browser looks landings up in that table and draws them with floating-point coordinates; the drawing is not checked. The figure samples only positive positions up to 2 and steps that fit 1 at most twelve times.',
    leanLinks: [
      { label: 'A common step exists exactly for positive quotients', path: 'Tessella/Proofs/Core/NumberLine.lean', theorem: 'commonStep_iff' },
    ],
  },
};
