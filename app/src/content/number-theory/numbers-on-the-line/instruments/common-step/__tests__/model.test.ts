import { describe, expect, it } from 'vitest';
import {
  FLAG_POSITIONS,
  MAX_PIECES,
  UNIT_FLAG,
  exactFlag,
  fitsStep,
  landing,
  nearestMark,
  nudgeStep,
  readStep,
  settleFlag,
  settleStep,
  shiftFlag,
  shiftPieces,
  snapFlag,
  snapStep,
  stepCapture,
  stretchStep,
} from '../model';

const threeQuarters = exactFlag(3, 4);

describe('landing', () => {
  it('names the flag only when one step lands on both 1 and the flag', () => {
    expect(readStep(fitsStep(4), threeQuarters)).toEqual({
      unit: { kind: 'lands', steps: 4 },
      flag: { kind: 'lands', steps: 3 },
      name: { steps: 3, pieces: 4, simplest: threeQuarters },
    });
    expect(readStep(fitsStep(3), threeQuarters)).toEqual({
      unit: { kind: 'lands', steps: 3 },
      flag: { kind: 'straddles', short: 2 },
    });
  });

  it('lands on three quarters with exactly the steps that fit 1 a multiple of four times', () => {
    const hits = Array.from({ length: MAX_PIECES }, (_, index) => index + 1)
      .filter((pieces) => landing(fitsStep(pieces), threeQuarters).kind === 'lands');
    expect(hits).toEqual([4, 8, 12]);
    expect(landing(fitsStep(8), threeQuarters)).toEqual({ kind: 'lands', steps: 6 });
    expect(landing(fitsStep(12), threeQuarters)).toEqual({ kind: 'lands', steps: 9 });
  });

  it('lands on a whole number with every step that fits 1', () => {
    for (let pieces = 1; pieces <= MAX_PIECES; pieces++) {
      expect(landing(fitsStep(pieces), exactFlag(2, 1))).toEqual({ kind: 'lands', steps: 2 * pieces });
    }
  });

  it('never reports an exact landing for an unsnapped step or flag', () => {
    const loose = { kind: 'loose', length: 0.3 } as const;
    expect(readStep(loose, threeQuarters)).toEqual({
      unit: { kind: 'straddles', short: 3 },
      flag: { kind: 'straddles', short: 2 },
    });
    // A decimal that prints as 0.75 is still not the exact point 3/4.
    expect(readStep(fitsStep(4), { kind: 'loose', value: 0.75 }).name).toBeUndefined();
    expect(landing({ kind: 'loose', length: 0.25 }, UNIT_FLAG).kind).toBe('straddles');
  });
});

describe('step snapping', () => {
  it('keeps a near miss loose and pulls a close mark onto 1', () => {
    expect(snapStep(0.3)).toEqual({ kind: 'loose', length: 0.3 });
    expect(snapStep(0.26)).toEqual(fitsStep(4));
    expect(snapStep(0.27)).toEqual({ kind: 'loose', length: 0.27 });
    expect(snapStep(5)).toEqual(fitsStep(1));
    expect(snapStep(0.01)).toEqual(fitsStep(MAX_PIECES));
  });

  it('never lets two neighbouring fits claim the same step length', () => {
    for (let pieces = 1; pieces < MAX_PIECES; pieces++) {
      const longerReach = (1 - stepCapture(pieces)) / pieces;
      const shorterReach = (1 + stepCapture(pieces + 1)) / (pieces + 1);
      expect(shorterReach, `between ${pieces} and ${pieces + 1}`).toBeLessThan(longerReach);
      const between = (shorterReach + longerReach) / 2;
      expect(snapStep(between).kind).toBe('loose');
    }
  });

  it('stretches the row by the held mark', () => {
    // Pulling the fourth mark back to four fifths puts the fifth mark on 1.
    expect(stretchStep(4, 0.8)).toEqual(fitsStep(5));
    expect(stretchStep(4, 4 / 3)).toEqual(fitsStep(3));
    expect(stretchStep(4, 0.9)).toEqual({ kind: 'loose', length: 0.225 });
  });

  it('reaches near misses and exact fits from the keyboard', () => {
    const nudged = nudgeStep(fitsStep(4), 0.01);
    expect(nudged).toEqual({ kind: 'loose', length: 0.26 });
    expect(nearestMark(nudged)).toBe(4);
    expect(settleStep(nudged)).toEqual(fitsStep(4));
    expect(nudgeStep(nudged, -0.01)).toEqual(fitsStep(4));

    expect(shiftPieces(fitsStep(4), -1)).toEqual(fitsStep(5));
    expect(shiftPieces(fitsStep(4), 1)).toEqual(fitsStep(3));
    expect(shiftPieces({ kind: 'loose', length: 0.3 }, 1)).toEqual(fitsStep(3));
    expect(shiftPieces({ kind: 'loose', length: 0.3 }, -1)).toEqual(fitsStep(4));
    expect(shiftPieces(fitsStep(1), 1)).toEqual(fitsStep(1));
    expect(shiftPieces(fitsStep(MAX_PIECES), -1)).toEqual(fitsStep(MAX_PIECES));
  });
});

describe('flag positions', () => {
  it('reduces a position to its simplest counts', () => {
    expect(exactFlag(6, 8)).toEqual(threeQuarters);
    expect(exactFlag(24, 12)).toEqual(exactFlag(2, 1));
    expect(() => exactFlag(1, 13)).toThrow(RangeError);
    expect(() => exactFlag(5, 2)).toThrow(RangeError);
  });

  it('catches on a mark of the current step while dragging and stays loose between marks', () => {
    expect(snapFlag(0.71, fitsStep(10))).toEqual(exactFlag(7, 10));
    expect(snapFlag(0.75, fitsStep(10))).toEqual({ kind: 'loose', value: 0.75 });
    expect(snapFlag(0.75, { kind: 'loose', length: 0.25 })).toEqual({ kind: 'loose', value: 0.75 });
  });

  it('always comes to rest on an exact position', () => {
    expect(settleFlag(0.752, fitsStep(3))).toEqual(threeQuarters);
    expect(settleFlag(0.71, fitsStep(10))).toEqual(exactFlag(7, 10));
    expect(settleFlag(2.4, fitsStep(3))).toEqual(exactFlag(2, 1));
    expect(settleFlag(-1, fitsStep(3))).toEqual(exactFlag(1, 12));
  });

  it('steps through every exact position in order without repeats', () => {
    for (let index = 1; index < FLAG_POSITIONS.length; index++) {
      const previous = FLAG_POSITIONS[index - 1];
      const next = FLAG_POSITIONS[index];
      expect(previous.numerator * next.denominator).toBeLessThan(next.numerator * previous.denominator);
    }
    expect(FLAG_POSITIONS[0]).toEqual(exactFlag(1, 12));
    expect(FLAG_POSITIONS.at(-1)).toEqual(exactFlag(2, 1));
    expect(shiftFlag(threeQuarters, fitsStep(3), 1, true)).toEqual(exactFlag(7, 9));
    expect(shiftFlag(threeQuarters, fitsStep(3), -1, true)).toEqual(exactFlag(8, 11));
  });

  it('moves a resting flag to the next mark of the current step', () => {
    expect(shiftFlag(threeQuarters, fitsStep(3), 1, false)).toEqual(exactFlag(1, 1));
    expect(shiftFlag(threeQuarters, fitsStep(3), -1, false)).toEqual(exactFlag(2, 3));
    expect(shiftFlag(threeQuarters, fitsStep(4), -1, false)).toEqual(exactFlag(1, 2));
    expect(shiftFlag(exactFlag(2, 1), fitsStep(4), 1, false)).toEqual(exactFlag(2, 1));
    expect(shiftFlag(threeQuarters, { kind: 'loose', length: 0.3 }, 1, false)).toEqual(exactFlag(5, 6));
  });
});
