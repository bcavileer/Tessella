import { lazy } from 'react';
import type { Chapter } from '../../../types';

const Parity = lazy(() =>
  import('../instruments/parity/instrument').then((module) => ({ default: module.Parity })),
);

export const noStepFitsTheDiagonal: Chapter = {
  title: 'No step fits the diagonal',
  idea: 'No positive rational number has square 2, so the diagonal cannot be measured by a common step with the side.',
  body: [
    'Suppose a common step fits the unit side $q$ times and the diagonal $p$ times. Then the diagonal-to-side ratio would be $p/q$, a rational number. Conversely, if that ratio were rational, a step one $q$th of the side would fit both lengths. Thus a common step exists exactly when the diagonal length is rational.',
    'Assume for contradiction that $\\sqrt{2}=p/q$, written in lowest terms with positive integers $p$ and $q$. Squaring gives $p^2=2q^2$, so $p^2$ is even and therefore $p$ is even. Write $p=2k$; substitution gives $q^2=2k^2$, so $q$ is even too. The figure follows these steps for particular pairs; trying pairs illustrates the argument but does not replace it.',
    'Both numerator and denominator are even, contradicting that $p/q$ was in lowest terms. No common step can fit both the side and diagonal: the diagonal is irrational. The one-square misses in the previous chapter can get arbitrarily small, but they never become an exact shared measure.',
  ],
  instrument: {
    caption: 'Can p² equal 2q²?',
    Component: Parity,
  },
  fieldNote:
    'The lowest-terms assumption is essential: the contradiction is that both counts must share a factor of 2, so the fraction could have been reduced.',
  proofBoundary: {
    proved:
      'Exact model: p² = 2q² forces p and q to be even, no positive integers satisfy p² = 2q², and no common step fits both the unit side and a length of √2. The figure’s squares and parities are evaluated from Lean definitions.',
    open:
      'Runtime correspondence: the figure tries only counts from 1 to 16 and lists the steps of the argument for each pair; trying pairs is an illustration, and the theorems carry the general claim. The Lean proof that no common step fits uses Mathlib’s theorem that √2 is irrational.',
    leanLinks: [
      { label: 'Equal squares force both counts to be even', path: 'Tessella/Proofs/Core/NumberLine.lean', theorem: 'even_of_square_eq_twice_square' },
      { label: 'No positive counts satisfy p² = 2q²', path: 'Tessella/Proofs/Core/NumberLine.lean', theorem: 'no_positive_square_ratio' },
      { label: 'No common step fits the side and the diagonal', path: 'Tessella/Proofs/Core/NumberLine.lean', theorem: 'no_common_step' },
    ],
  },
};
