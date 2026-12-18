import { describe, expect, it } from 'vitest';
import { arrangement, placeTriangle, settle } from '../model';
import { DIAGONAL } from '../../number-line-data';
import type { Vertex } from '../model';

const sides = (triangle: readonly Vertex[]) =>
  triangle.map((vertex, index) => {
    const next = triangle[(index + 1) % 3];
    return Math.hypot(next[0] - vertex[0], next[1] - vertex[1]);
  });

describe('diagonal rearrangement model', () => {
  it('starts and ends exactly on the generated arrangements', () => {
    expect(arrangement(0)).toEqual(DIAGONAL.initial);
    expect(arrangement(1)).toEqual(DIAGONAL.final);
  });

  it('moves each triangle rigidly and continuously into its final place', () => {
    DIAGONAL.initial.forEach((start, index) => {
      const end = DIAGONAL.final[index];
      for (const t of [0.25, 0.5, 0.75]) {
        sides(placeTriangle(start, end, t)).forEach((side, k) => expect(side).toBeCloseTo(sides(start)[k], 12));
      }
      placeTriangle(start, end, 1 - 1e-9).forEach(([x, y], k) => {
        expect(x).toBeCloseTo(end[k][0], 6);
        expect(y).toBeCloseTo(end[k][1], 6);
      });
    });
  });

  it('settles a released slider on the nearer arrangement', () => {
    expect(settle(0.49)).toBe(0);
    expect(settle(0.5)).toBe(1);
  });
});
