// Model for the parity figure. Squares, twice-squares and parities of the
// counts 1–16 are read from the Lean-generated table.
import { PARITY } from '../number-line-data';
import type { ParityReading } from '../number-line-data';

export const MIN_COUNT = PARITY[0].count;
export const MAX_COUNT = PARITY[PARITY.length - 1].count;

export type ParityOutcome =
  /** p is odd, so p² is odd and cannot equal the even number 2q². */
  | { kind: 'p-odd' }
  /** p = 2k is even, so p² = 2q² would need q² = 2k², but q is odd. */
  | { kind: 'q-odd'; k: number; halfSquare: number }
  /** p and q are both even, so p/q is not in lowest terms. */
  | { kind: 'both-even'; k: number; halfSquare: number };

export interface ParityCheck {
  p: ParityReading;
  q: ParityReading;
  outcome: ParityOutcome;
}

export function reading(count: number): ParityReading {
  const row = PARITY[count - MIN_COUNT];
  if (!row) throw new RangeError(`No parity reading for ${count}.`);
  return row;
}

export function checkPair(pCount: number, qCount: number): ParityCheck {
  const p = reading(pCount);
  const q = reading(qCount);
  if (!p.even) return { p, q, outcome: { kind: 'p-odd' } };
  const k = pCount / 2;
  const halfSquare = reading(k).twiceSquare;
  return { p, q, outcome: q.even ? { kind: 'both-even', k, halfSquare } : { kind: 'q-odd', k, halfSquare } };
}
