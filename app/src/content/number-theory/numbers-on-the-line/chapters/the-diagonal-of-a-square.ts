import { lazy } from 'react';
import type { Chapter } from '../../../types';

const DiagonalRearrangement = lazy(() =>
  import('../instruments/diagonal-rearrangement/instrument').then((module) => ({ default: module.DiagonalRearrangement })),
);

export const theDiagonalOfASquare: Chapter = {
  title: 'The diagonal of a square',
  idea: 'The diagonal of a unit square is the side of a square with area exactly 2.',
  body: [
    'Draw a diagonal across a square whose sides have length 1. It divides the square into two right triangles, each with legs 1 and 1. Now take four copies of that triangle and arrange them inside a square of side 2, with their hypotenuses enclosing a smaller, tilted square. The figure carries out this rearrangement.',
    'The outer square has area 4. Each of the four triangles has area $1/2$, so together they occupy area 2; the tilted square left between them therefore has area $4-2=2$. Its sides are the original triangles’ hypotenuses, so the square built on the diagonal has area exactly 2.',
    'If the diagonal length is called $d$, the area of its square is $d^2$, hence $d^2=2$ and $d=\\sqrt{2}$. This determines the length exactly without needing a decimal approximation; the next chapter looks at fractions that come close to it.',
  ],
  instrument: {
    caption: 'Where do the four triangles go?',
    Component: DiagonalRearrangement,
  },
  fieldNote:
    'The rearrangement compares areas without measuring the diagonal as a decimal: four half-unit triangles leave exactly two square units for the square on the diagonal.',
  proofBoundary: {
    proved:
      'Exact model: the four corner triangles and the tilted square cover the 2-by-2 square with disjoint interiors, and the tilted square has four equal sides of squared length 2 meeting at right angles. The figure’s start and end positions come from the same Lean data.',
    open:
      'Runtime correspondence: the motion between the two arrangements is computed in the browser with floating-point arithmetic and is not checked. Lean states the area count through the covering and disjointness theorems rather than as a separate area theorem.',
    leanLinks: [
      { label: 'The pieces cover the 2-by-2 square', path: 'Tessella/Proofs/Core/NumberLine.lean', theorem: 'rearrangement_covers' },
      { label: 'The pieces do not overlap', path: 'Tessella/Proofs/Core/NumberLine.lean', theorem: 'rearrangement_disjoint' },
      { label: 'The tilted square has sides of squared length 2', path: 'Tessella/Proofs/Core/NumberLine.lean', theorem: 'diagonal_geometry' },
    ],
  },
};
