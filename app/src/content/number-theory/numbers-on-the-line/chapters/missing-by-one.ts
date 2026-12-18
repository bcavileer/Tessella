import type { Chapter } from '../../../types';

export const missingByOne: Chapter = {
  title: 'Missing by one',
  idea: 'Some fractions approximate the diagonal so closely that the two relevant square areas differ by just one small square.',
  body: [
    'If a unit side is divided into $q$ equal steps, a diagonal of length $\\sqrt{2}$ would span $q\\sqrt{2}$ of them. A whole-number count $p$ is a rational approximation $p/q$. Compare the square areas in these small units: the square on $p$ has area $p^2$, while the square on the diagonal has area $2q^2$.',
    'For $p/q=1/1$, the difference $p^2-2q^2$ is $-1$; for $3/2$ it is $+1$; for $7/5$ it is $-1$; and for $17/12$ it is $+1$. Each candidate square misses the diagonal’s square by exactly one small square, alternately falling short and going over.',
    'The pairs continue by replacing $(p,q)$ with $(p+2q,p+q)$. The new difference is $(p+2q)^2-2(p+q)^2=-(p^2-2q^2)$, so it keeps absolute value 1 while its sign flips. The denominator grows, making each small square smaller. In fact, $|p/q-\\sqrt{2}|=1/[q^2(p/q+\\sqrt{2})]$, which tends to zero as $q$ grows. These close approximations still do not make the diagonal a fraction; the next argument rules out an exact fit.',
  ],
  fieldNote:
    'The denominators 1, 2, 5, 12, 29, … are Pell numbers. Here they arise from a recurrence that produces rational approximations whose squared-area error alternates between plus and minus one.',
  proofBoundary: {
    proved:
      'The recurrence and the identity $p^2-2q^2=\\pm1$ explain the displayed approximations and show their errors tend to zero. This argument is not formalized in Lean.',
    open:
      'Exact model: the approximation recurrence and its error bound are not formalized. Runtime correspondence: none; the chapter gives exact integer calculations and has no interactive figure.',
  },
};
