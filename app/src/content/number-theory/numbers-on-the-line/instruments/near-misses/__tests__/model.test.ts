import { describe, expect, it } from 'vitest';
import { APPROXIMATIONS, cornerGap, readApproximation } from '../model';

describe('near-miss model', () => {
  it('gives the next pair by the recurrence and none after the last', () => {
    expect(readApproximation(2).next).toEqual({ p: 17, q: 12 });
    expect(readApproximation(APPROXIMATIONS.length - 1).next).toBeNull();
  });

  it('draws the p/q square outside the diagonal square exactly when p² > 2q²', () => {
    for (const row of APPROXIMATIONS) expect(Math.sign(cornerGap(row))).toBe(Math.sign(row.difference));
  });
});
