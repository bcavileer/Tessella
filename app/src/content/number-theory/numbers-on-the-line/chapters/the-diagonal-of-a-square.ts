import type { Chapter } from '../../../types';

export const theDiagonalOfASquare: Chapter = {
  title: 'The diagonal of a square',
  idea: 'The diagonal of a unit square is the side of a square with area exactly 2.',
  body: [
    'Draw a diagonal across a square whose sides have length 1. It divides the square into two right triangles, each with legs 1 and 1. Now take four copies of that triangle and arrange them inside a square of side 2, with their hypotenuses enclosing a smaller, tilted square.',
    'The outer square has area 4. Each of the four triangles has area $1/2$, so together they occupy area 2; the tilted square left between them therefore has area $4-2=2$. Its sides are the original triangles’ hypotenuses, so the square built on the diagonal has area exactly 2.',
    'If the diagonal length is called $d$, the area of its square is $d^2$, hence $d^2=2$ and $d=\\sqrt{2}$. This determines the length exactly without needing a decimal approximation; the next chapter looks at fractions that come close to it.',
  ],
  fieldNote:
    'The rearrangement compares areas without measuring the diagonal as a decimal: four half-unit triangles leave exactly two square units for the square on the diagonal.',
  proofBoundary: {
    proved:
      'The area rearrangement in the text establishes that the square on the unit-square diagonal has area 2, hence the diagonal length is the positive square root of 2. This argument is not formalized in Lean.',
    open:
      'Exact model: no theorem about the square diagonal is formalized. Runtime correspondence: none; the chapter uses a geometric area argument and has no interactive figure.',
  },
};
