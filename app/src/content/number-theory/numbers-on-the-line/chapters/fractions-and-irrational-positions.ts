import { lazy } from 'react';
import type { Chapter } from '../../../types';

const NumberLinePilot = lazy(() =>
  import('../instruments/number-line-pilot').then((module) => ({ default: module.NumberLinePilot })),
);

export const fractionsAndIrrationalPositions: Chapter = {
  title: 'Fractions and irrational positions',
  idea: 'Fractions occur between any two distinct rational numbers, while √2 and φ are exact positions that no fraction reaches.',
  body: [
    'Drag the point between 0 and 1, then zoom in: the line reveals more fractions, but only a finite sample at each scale. If $a<b$ are rational, their midpoint $(a+b)/2$ is another rational strictly between them. So the rational numbers have no gaps, even though no drawing can mark them all.',
    'Move the point to $\\sqrt{2}$. If $\\sqrt{2}=p/q$ in lowest terms, then $p^2=2q^2$, so $p$ is even; substituting $p=2k$ makes $q$ even too, a contradiction. The marked position is exact, while its decimal coordinate is only an approximation.',
    'The golden ratio $\\varphi=(1+\\sqrt{5})/2$ is irrational as well: if $\\varphi$ were rational, then $\\sqrt{5}=2\\varphi-1$ would be rational. But $\\sqrt{5}=a/b$ in lowest terms would give $a^2=5b^2$, forcing 5 to divide both $a$ and $b$. These are positions, not gaps in the fractions: between every two fractions there is another. [[aperiodic/the-silver-ratio|The silver ratio]] shows where $\\varphi$ reappears in geometry; [[proof-and-verification/exact-numbers|exact numbers]] explains how exact values can have approximate screen coordinates.',
  ],
  instrument: {
    caption: 'Move from fractions to irrational positions',
    Component: NumberLinePilot,
  },
  fieldNote:
    'There is no “next fraction” after any given fraction: taking the midpoint with any larger fraction produces a new one in between.',
  proofBoundary: {
    proved:
      'Exact model: the midpoint argument establishes that rational numbers are dense, and prime-divisibility arguments show that √2 and φ are irrational. These elementary proofs are given in the chapter text, not formalized in Lean.',
    open:
      'The drawing shows only finitely many rational ticks at a time. Its screen coordinates are floating-point approximations; the instrument does not prove density or certify viewport positions.',
  },
};
