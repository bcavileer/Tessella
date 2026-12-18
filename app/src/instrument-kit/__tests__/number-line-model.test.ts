import { describe, expect, it } from 'vitest';
import {
  denominatorForScale,
  formatNumberLinePosition,
  rationalTarget,
  snapNumberLinePosition,
} from '../number-line-model';

describe('number-line model', () => {
  it('keeps a fraction exactly as given and rejects a non-positive denominator', () => {
    expect(rationalTarget(6, 8)).toMatchObject({
      id: 'q:6/8',
      numerator: 6,
      denominator: 8,
      label: '6/8',
      value: 0.75,
    });
    expect(rationalTarget(2, 1).label).toBe('2');
    expect(() => rationalTarget(3, -4)).toThrow(RangeError);
    expect(() => rationalTarget(3, 0)).toThrow(RangeError);
  });

  it('increases displayed rational detail with zoom and rejects invalid scales', () => {
    expect(denominatorForScale(48)).toBe(1);
    expect(denominatorForScale(240)).toBe(3);
    expect(denominatorForScale(960)).toBe(12);
    expect(() => denominatorForScale(0)).toThrow(RangeError);
  });

  it('snaps only within the screen-space capture distance', () => {
    const half = rationalTarget(1, 2);
    const phi = { kind: 'irrational', id: 'phi', label: 'φ', value: (1 + Math.sqrt(5)) / 2 } as const;
    expect(snapNumberLinePosition(0.505, [half, phi], 240, 14).position).toBe(half);
    expect(snapNumberLinePosition(phi.value + 0.01, [half, phi], 240, 14).position).toBe(phi);

    const nearMiss = snapNumberLinePosition(0.6, [half, phi], 240, 14).position;
    expect(nearMiss).toEqual({ kind: 'approximate', value: 0.6 });
    expect(formatNumberLinePosition(nearMiss)).toBe('≈0.6');
  });

  it('keeps named irrational targets distinct from their decimal coordinates', () => {
    const sqrt2 = { kind: 'irrational', id: 'sqrt2', label: '√2', value: Math.SQRT2 } as const;
    const selected = snapNumberLinePosition(sqrt2.value + 0.01, [sqrt2], 240, 14).position;
    expect(selected).toBe(sqrt2);
    expect(formatNumberLinePosition(selected)).toMatch(/^√2 ≈ 1\.4142$/);
  });
});
