import { describe, expect, it } from 'vitest';
import { MAX_COUNT, checkPair } from '../model';

describe('parity model', () => {
  it('decides each pair at the first parity mismatch', () => {
    expect(checkPair(7, 5).outcome).toEqual({ kind: 'p-odd' });
    expect(checkPair(4, 3).outcome).toEqual({ kind: 'q-odd', k: 2, halfSquare: 8 });
    expect(checkPair(4, 2).outcome).toEqual({ kind: 'both-even', k: 2, halfSquare: 8 });
  });

  it('never finds p² = 2q² among the sampled counts', () => {
    for (let p = 1; p <= MAX_COUNT; p++) {
      for (let q = 1; q <= MAX_COUNT; q++) {
        const { p: pRow, q: qRow } = checkPair(p, q);
        expect(pRow.square).not.toBe(qRow.twiceSquare);
      }
    }
  });

  it('rejects counts outside the generated table', () => {
    expect(() => checkPair(MAX_COUNT + 1, 1)).toThrow(RangeError);
  });
});
