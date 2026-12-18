import { describe, expect, it } from 'vitest';
import { parseHeadlineTheorems } from '../proof-ledger';

describe('headline theorem ledger', () => {
  it('validates the generated theorem entries before exposing proof links', () => {
    const theorem = {
      name: 'sample_theorem',
      module: 'Tessella.Proofs.Sample',
      path: 'Tessella/Proofs/Sample.lean',
      assurance: 'exactModel',
    };
    expect(parseHeadlineTheorems({ schemaVersion: 1, theorems: [theorem] })).toEqual([theorem]);
    expect(() => parseHeadlineTheorems({
      schemaVersion: 1,
      theorems: [{ ...theorem, path: '../Sample.lean' }],
    })).toThrow(/invalid entry/);
    expect(() => parseHeadlineTheorems({
      schemaVersion: 1,
      theorems: [theorem, theorem],
    })).toThrow(/duplicate/);
  });
});
