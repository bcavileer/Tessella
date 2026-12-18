import type { Chapter } from '../../../types';

export const noNextFraction: Chapter = {
  title: 'No next fraction',
  idea: 'Between any two distinct rational numbers lies another rational number, so fractions have no immediate neighbours.',
  body: [
    'Take two rational numbers $a$ and $b$ with $a<b$. Their midpoint, $(a+b)/2$, is also rational: adding two fractions and dividing by 2 still gives a quotient of integers with a nonzero denominator. It lies strictly between them, because it is half the positive distance from $a$ to $b$ away from each endpoint.',
    'This rules out a next fraction after any given one. If $b$ were the next rational number after $a$, their midpoint would be another rational strictly between them, contradicting that claim. The same argument in reverse shows that no rational number has an immediate predecessor either.',
    'Repeating the midpoint construction can make more fractions between the same endpoints. This density does not say that every point on the line is rational: the diagonal in a later chapter will give an exact point that no fraction names.',
  ],
  fieldNote:
    'Density means every interval with distinct rational endpoints contains another rational; it does not mean that rational numbers exhaust the number line.',
  proofBoundary: {
    proved:
      'The midpoint argument in the text proves that between any two distinct rational numbers there is another rational, so none has an immediate neighbour. This proof is not formalized in Lean.',
    open:
      'Exact model: no theorem about rational density is formalized. Runtime correspondence: none; the chapter gives a symbolic midpoint argument and has no interactive figure.',
  },
};
