import { lazy } from 'react';
import type { Chapter } from '../../../types';

const NearMisses = lazy(() =>
  import('../instruments/near-misses/instrument').then((module) => ({ default: module.NearMisses })),
);

export const missingByOne: Chapter = {
  title: 'Missing by one',
  idea: 'Some fractions approximate the diagonal so closely that the two relevant square areas differ by just one small square.',
  body: [
    'If a unit side is divided into $q$ equal steps, a diagonal of length $\\sqrt{2}$ would span $q\\sqrt{2}$ of them. A whole-number count $p$ is a rational approximation $p/q$. Compare the square areas in these small units: the square on $p$ has area $p^2$, while the square on the diagonal has area $2q^2$.',
    'For $p/q=1/1$, the difference $p^2-2q^2$ is $-1$; for $3/2$ it is $+1$; for $7/5$ it is $-1$; and for $17/12$ it is $+1$. Each candidate square misses the diagonal’s square by exactly one small square, alternately falling short and going over. The figure steps through these pairs and magnifies one corner, so the single-square miss stays visible as it shrinks.',
    'The pairs continue by replacing $(p,q)$ with $(p+2q,p+q)$. The new difference is $(p+2q)^2-2(p+q)^2=-(p^2-2q^2)$, so it keeps absolute value 1 while its sign flips. The denominator grows, making each small square smaller. In fact, $|p/q-\\sqrt{2}|=1/[q^2(p/q+\\sqrt{2})]$, which tends to zero as $q$ grows. These close approximations still do not make the diagonal a fraction; the next argument rules out an exact fit.',
  ],
  instrument: {
    caption: 'How close does each fraction come?',
    Component: NearMisses,
  },
  fieldNote:
    'The denominators 1, 2, 5, 12, 29, … are Pell numbers. Here they arise from a recurrence that produces rational approximations whose squared-area error alternates between plus and minus one.',
  proofBoundary: {
    proved:
      'Exact model: the recurrence starting from 1/1 gives p² − 2q² = −1 and +1 alternately, the error |p/q − √2| equals 1/[q²(p/q + √2)], and the approximations tend to √2. The figure’s table of pairs is evaluated from the same Lean definitions.',
    open:
      'Runtime correspondence: the figure shows only the first eight pairs, and its drawing and magnification use floating-point arithmetic that is not checked. Whether these are the closest fractions with their denominators is not claimed or proved.',
    leanLinks: [
      { label: 'The difference alternates between −1 and +1', path: 'Tessella/Proofs/Core/NumberLine.lean', theorem: 'approximation_sign' },
      { label: 'The exact size of the error', path: 'Tessella/Proofs/Core/NumberLine.lean', theorem: 'approximation_error' },
      { label: 'The approximations converge to √2', path: 'Tessella/Proofs/Core/NumberLine.lean', theorem: 'approximation_converges' },
    ],
  },
};
