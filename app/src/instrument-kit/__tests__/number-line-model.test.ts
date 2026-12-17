import { describe, expect, it } from 'vitest';
import {
  denominatorForScale,
  formatNumberLinePosition,
  rationalTarget,
  rationalTicks,
  snapNumberLinePosition,
} from '../number-line-model';

describe('number-line model', () => {
  it('reduces rational targets and enumerates unique fraction ticks', () => {
    expect(rationalTarget(6, -8)).toMatchObject({
      numerator: -3,
      denominator: 4,
      label: '-3/4',
      value: -0.75,
    });

    const ticks = rationalTicks(0, 1, 3);
    expect(ticks.map(({ label }) => label)).toEqual(['0', '1/3', '1/2', '2/3', '1']);
    expect(new Set(ticks.map(({ id }) => id)).size).toBe(ticks.length);
  });

  it('increases displayed rational detail with zoom and rejects invalid scales', () => {
    expect(denominatorForScale(48)).toBe(1);
    expect(denominatorForScale(240)).toBe(3);
    expect(denominatorForScale(960)).toBe(12);
    expect(() => denominatorForScale(0)).toThrow(RangeError);
    expect(() => rationalTicks(1, 0, 2)).toThrow(RangeError);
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
