import { describe, expect, it } from 'vitest';
import {
  describeGridMove,
  snapGridAngle,
  snapGridPosition,
  squareGridMotion,
} from '../square-grid-motion';

describe('squareGridMotion', () => {
  it('distinguishes a wrong pivot from a wrong turn angle', () => {
    expect(squareGridMotion({ kind: 'turn', angle: 90, x: 50, y: 50 })).toMatchObject({
      status: 'match',
      aligned: true,
      cornersMatch: true,
      matrix: 'matrix(0 1 -1 0 1 0)',
    });
    expect(squareGridMotion({ kind: 'turn', angle: 90, x: 50, y: 0 })).toMatchObject({
      status: 'offset',
      aligned: true,
      cornersMatch: false,
      matrix: 'matrix(0 1 -1 0 0.5 -0.5)',
    });
    expect(squareGridMotion({ kind: 'turn', angle: 180, x: 50, y: 0 }).status).toBe('match');
    expect(squareGridMotion({ kind: 'turn', angle: 45, x: 50, y: 50 })).toMatchObject({
      status: 'directions',
      aligned: false,
      cornersMatch: false,
    });
  });

  it('preserves a near miss during a slide and snaps to an exact lattice shift on release', () => {
    const near = { kind: 'slide', x: 99, y: -102 } as const;
    expect(squareGridMotion(near).status).toBe('offset');
    expect(squareGridMotion(snapGridPosition(near)).status).toBe('match');

    const half = { ...near, x: 50 };
    expect(snapGridPosition(half)).toEqual(half);
    expect(squareGridMotion(half).status).toBe('offset');
  });

  it('matches all four D4 mirror orientations on exact lines and rejects offsets and slants', () => {
    expect(squareGridMotion({ kind: 'mirror', x: 50, y: 0, angle: 0 }).status).toBe('match');
    expect(squareGridMotion({ kind: 'mirror', x: 50, y: 50, angle: 0 }).status).toBe('match');
    expect(squareGridMotion({ kind: 'mirror', x: 50, y: 25, angle: 0 }).status).toBe('offset');
    expect(squareGridMotion({ kind: 'mirror', x: 0, y: 50, angle: 90 }).status).toBe('match');
    expect(squareGridMotion({ kind: 'mirror', x: 50, y: 50, angle: 45 }).status).toBe('match');
    expect(squareGridMotion({ kind: 'mirror', x: 50, y: 25, angle: 45 }).status).toBe('offset');
    expect(squareGridMotion({ kind: 'mirror', x: 50, y: 50, angle: 135 }).status).toBe('match');
    expect(squareGridMotion({ kind: 'mirror', x: 50, y: 25, angle: 135 }).status).toBe('offset');
    expect(squareGridMotion({ kind: 'mirror', x: 50, y: 50, angle: 23 }).status).toBe('directions');

    expect(squareGridMotion(snapGridPosition({ kind: 'mirror', x: 50, y: 47, angle: 0 })).status).toBe('match');
    expect(squareGridMotion(snapGridPosition({ kind: 'mirror', x: 50, y: 54, angle: 45 })).status).toBe('match');
    expect(squareGridMotion(snapGridPosition({ kind: 'mirror', x: 50, y: 46, angle: 135 })).status).toBe('match');
    expect(snapGridAngle(88)).toBe(90);
    expect(snapGridAngle(43, 45, 5)).toBe(45);
    expect(snapGridAngle(20, 45, 5)).toBe(20);
  });

  it('describes geometric landmarks and flags approximate positions', () => {
    expect(describeGridMove({ kind: 'turn', x: 50, y: 50, angle: 90 })).toEqual({
      summary: '90° about a tile centre',
      exact: true,
    });
    expect(describeGridMove({ kind: 'turn', x: 50, y: 0, angle: 90 })).toEqual({
      summary: '90° about an edge midpoint',
      exact: true,
    });
    expect(describeGridMove({ kind: 'turn', x: 47, y: 12, angle: 88 }).exact).toBe(false);
    expect(describeGridMove({ kind: 'slide', x: 94, y: 0 }).summary).toContain('approx.');
    expect(describeGridMove({ kind: 'mirror', x: 50, y: 50, angle: 45 }).summary).toContain(
      'Diagonal mirror (45°)',
    );
  });
});
