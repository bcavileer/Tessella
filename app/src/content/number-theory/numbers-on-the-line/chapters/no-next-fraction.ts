import { lazy } from 'react';
import type { Chapter } from '../../../types';

const Midpoint = lazy(() =>
  import('../instruments/midpoint/instrument').then((module) => ({ default: module.Midpoint })),
);

export const noNextFraction: Chapter = {
  title: 'No next fraction',
  idea: 'Between any two distinct rational numbers lies another rational number, so fractions have no immediate neighbours.',
  body: [
    'Take two rational numbers $a$ and $b$ with $a<b$. Their midpoint, $(a+b)/2$, is also rational: adding two fractions and dividing by 2 still gives a quotient of integers with a nonzero denominator. It lies strictly between them, because it is half the positive distance from $a$ to $b$ away from each endpoint.',
    'This rules out a next fraction after any given one. If $b$ were the next rational number after $a$, their midpoint would be another rational strictly between them, contradicting that claim. The same argument in reverse shows that no rational number has an immediate predecessor either.',
    'In the figure, drag $a$ and $b$ as close together as the marks allow: their midpoint is still another fraction between them, often with a larger denominator than any mark. Repeating the midpoint construction can make more fractions between the same endpoints. This density does not say that every point on the line is rational: the diagonal in a later chapter will give an exact point that no fraction names.',
  ],
  instrument: {
    caption: 'Is there a fraction between these two?',
    Component: Midpoint,
  },
  fieldNote:
    'Density means every interval with distinct rational endpoints contains another rational; it does not mean that rational numbers exhaust the number line.',
  proofBoundary: {
    proved:
      'Exact model: for rational numbers a < b, the midpoint (a + b)/2 is rational and lies strictly between them. The midpoints shown in the figure are evaluated from the same Lean definition when the site is built.',
    open:
      'Runtime correspondence: the figure offers only endpoints in [0, 1] with denominators up to 8 and draws with floating-point coordinates, which are not checked. That no rational has an immediate neighbour follows from the theorem but is not stated separately in Lean.',
    leanLinks: [
      { label: 'The midpoint lies strictly between', path: 'Tessella/Proofs/Core/NumberLine.lean', theorem: 'midpoint_between' },
    ],
  },
};
