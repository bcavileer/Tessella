// Model for the near-miss figure: the approximations p/q and the exact
// differences p² − 2q² are read from the Lean-generated table.
import { APPROXIMATIONS } from '../number-line-data';
import type { Approximation } from '../number-line-data';

export { APPROXIMATIONS };
export type { Approximation };

export interface NearMissReading extends Approximation {
  next: { p: number; q: number } | null;
}

export function readApproximation(index: number): NearMissReading {
  const row = APPROXIMATIONS[index];
  const following = APPROXIMATIONS[index + 1];
  return { ...row, next: following ? { p: following.p, q: following.q } : null };
}

/**
 * Distance, in units of the side, between the top corners of two concentric
 * squares tilted by 45°: one with side √2 (the square on the diagonal) and one
 * with side p/q. Positive when the p/q square is larger. Used only for drawing.
 */
export function cornerGap({ p, q }: Approximation): number {
  return (p / q - Math.SQRT2) / Math.SQRT2;
}
