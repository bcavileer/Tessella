import type { Chapter } from '../../../types';

export const noStepFitsTheDiagonal: Chapter = {
  title: 'No step fits the diagonal',
  idea: 'No positive rational number has square 2, so the diagonal cannot be measured by a common step with the side.',
  body: [
    'Suppose a common step fits the unit side $q$ times and the diagonal $p$ times. Then the diagonal-to-side ratio would be $p/q$, a rational number. Conversely, if that ratio were rational, a step one $q$th of the side would fit both lengths. Thus a common step exists exactly when the diagonal length is rational.',
    'Assume for contradiction that $\\sqrt{2}=p/q$, written in lowest terms with positive integers $p$ and $q$. Squaring gives $p^2=2q^2$, so $p^2$ is even and therefore $p$ is even. Write $p=2k$; substitution gives $q^2=2k^2$, so $q$ is even too.',
    'Both numerator and denominator are even, contradicting that $p/q$ was in lowest terms. No common step can fit both the side and diagonal: the diagonal is irrational. The one-square misses in the previous chapter can get arbitrarily small, but they never become an exact shared measure.',
  ],
  fieldNote:
    'The lowest-terms assumption is essential: the contradiction is that both counts must share a factor of 2, so the fraction could have been reduced.',
  proofBoundary: {
    proved:
      'The parity argument in the text proves that the positive square root of 2 is irrational and hence that no common step measures both the unit side and its diagonal. This proof is not formalized in Lean.',
    open:
      'Exact model: no theorem about the irrationality of the square root of 2 is formalized. Runtime correspondence: none; the chapter gives an arithmetic proof and has no interactive figure.',
  },
};
