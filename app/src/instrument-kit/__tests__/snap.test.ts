import { describe, expect, it } from 'vitest';
import { snapAngle, snapPoint, snapScalar } from '../snap';

describe('instrument snap primitives', () => {
  it('distinguishes an exact grid hit from a captured approximation', () => {
    expect(snapScalar(100, 100, 8)).toEqual({
      value: 100,
      snapped: true,
      exact: true,
      distance: 0,
    });
    expect(snapScalar(94, 100, 8)).toEqual({
      value: 100,
      snapped: true,
      exact: false,
      distance: 6,
    });
    expect(snapScalar(90, 100, 8)).toEqual({
      value: 90,
      snapped: false,
      exact: false,
      distance: 10,
    });
  });

  it('snaps angles across the wraparound boundary', () => {
    expect(snapAngle(358, 60, 4)).toMatchObject({
      value: 0,
      snapped: true,
      exact: false,
      distance: 2,
    });
    expect(snapAngle(120, 60, 4)).toMatchObject({ value: 120, exact: true });
    expect(snapAngle(21, 60, 4)).toMatchObject({ value: 21, snapped: false });
  });

  it('selects the nearest two-dimensional landmark and preserves approximate misses', () => {
    const targets = [
      { id: 'centre', x: 0, y: 0 },
      { id: 'vertex', x: 3, y: 4 },
    ];
    expect(snapPoint({ x: 2.8, y: 4 }, targets, 0.3)).toMatchObject({
      value: { x: 3, y: 4 },
      target: targets[1],
      snapped: true,
      exact: false,
    });
    expect(snapPoint({ x: 2, y: 4 }, targets, 0.3)).toMatchObject({
      value: { x: 2, y: 4 },
      snapped: false,
      exact: false,
    });
  });

  it('rejects invalid intervals and captures instead of silently returning a fallback', () => {
    expect(() => snapScalar(1, 0, 1)).toThrow(RangeError);
    expect(() => snapAngle(1, 30, -1)).toThrow(RangeError);
    expect(() => snapPoint({ x: 0, y: 0 }, [], Number.NaN)).toThrow(RangeError);
  });
});
