// Model for the common-step instrument. Lengths are in units of the number
// line (the distance from 0 to 1). A step that fits 1 and a flag at rest are
// stored as whole numbers, and exact landings are read from the Lean-generated
// table rather than computed here.
import { COMMON_STEP } from '../number-line-data';

export const MAX_PIECES = 12;
export const LINE_END = 2;

export type Step =
  | { kind: 'fits'; pieces: number }
  | { kind: 'loose'; length: number };

export type Flag =
  | { kind: 'exact'; numerator: number; denominator: number }
  | { kind: 'loose'; value: number };

export type ExactFlag = Extract<Flag, { kind: 'exact' }>;

export type Landing =
  | { kind: 'lands'; steps: number }
  | { kind: 'straddles'; short: number };

export interface Reading {
  unit: Landing;
  flag: Landing;
  /** Present only when one step lands on both 1 and the flag. */
  name?: { steps: number; pieces: number; simplest: ExactFlag };
}

const MIN_LENGTH = 1 / MAX_PIECES;
const EXACT_NUDGE_CAPTURE = 1e-9;

function gcd(a: number, b: number): number {
  let left = Math.abs(a);
  let right = Math.abs(b);
  while (right !== 0) [left, right] = [right, left % right];
  return left;
}

function clamp(value: number, min: number, max: number): number {
  return Math.max(min, Math.min(max, value));
}

function requireFinite(value: number, name: string): void {
  if (!Number.isFinite(value)) throw new RangeError(`${name} must be a finite number.`);
}

export function exactFlag(numerator: number, denominator: number): ExactFlag {
  if (!Number.isInteger(numerator) || !Number.isInteger(denominator) || numerator < 1 || denominator < 1) {
    throw new RangeError('A flag position needs positive whole-number counts.');
  }
  const divisor = gcd(numerator, denominator);
  const reduced = { numerator: numerator / divisor, denominator: denominator / divisor };
  if (reduced.denominator > MAX_PIECES || reduced.numerator > LINE_END * reduced.denominator) {
    throw new RangeError(`A flag rests between 0 and ${LINE_END} on a step that fits 1 at most ${MAX_PIECES} times.`);
  }
  return { kind: 'exact', ...reduced };
}

export const UNIT_FLAG: ExactFlag = exactFlag(1, 1);

export function fitsStep(pieces: number): Step {
  if (!Number.isInteger(pieces) || pieces < 1 || pieces > MAX_PIECES) {
    throw new RangeError(`A step fits 1 between 1 and ${MAX_PIECES} times.`);
  }
  return { kind: 'fits', pieces };
}

export function stepLength(step: Step): number {
  return step.kind === 'fits' ? 1 / step.pieces : step.length;
}

export function flagValue(flag: Flag): number {
  return flag.kind === 'exact' ? flag.numerator / flag.denominator : flag.value;
}

/** How far the nearest mark may sit from 1 and still be pulled onto it. */
export function stepCapture(pieces: number): number {
  return Math.min(0.06, 0.45 / (pieces + 1));
}

/** Index of the mark nearest to 1. */
export function nearestMark(step: Step): number {
  return step.kind === 'fits' ? step.pieces : clamp(Math.round(1 / step.length), 1, MAX_PIECES);
}

export function snapStep(length: number, capture?: number): Step {
  requireFinite(length, 'Step length');
  const clamped = clamp(length, MIN_LENGTH, 1);
  const pieces = clamp(Math.round(1 / clamped), 1, MAX_PIECES);
  return Math.abs(pieces * clamped - 1) <= (capture ?? stepCapture(pieces))
    ? { kind: 'fits', pieces }
    : { kind: 'loose', length: clamped };
}

/** The row stretched so that its mark number `mark` sits at `position`. */
export function stretchStep(mark: number, position: number): Step {
  if (!Number.isInteger(mark) || mark < 1) throw new RangeError('A held mark is a positive whole number.');
  requireFinite(position, 'Mark position');
  return snapStep(position / mark);
}

export function nudgeStep(step: Step, delta: number): Step {
  requireFinite(delta, 'Step nudge');
  return snapStep(stepLength(step) + delta, EXACT_NUDGE_CAPTURE);
}

export function settleStep(step: Step): Step {
  return fitsStep(nearestMark(step));
}

/** Next step that fits 1: `direction` +1 is longer (fewer pieces), -1 is shorter. */
export function shiftPieces(step: Step, direction: 1 | -1): Step {
  if (step.kind === 'fits') return fitsStep(clamp(step.pieces - direction, 1, MAX_PIECES));
  const pieces = direction > 0 ? Math.floor(1 / step.length) : Math.ceil(1 / step.length);
  return fitsStep(clamp(pieces, 1, MAX_PIECES));
}

function positionIndex(flag: ExactFlag): number {
  const index = COMMON_STEP.positions.findIndex(
    ({ numerator, denominator }) => numerator === flag.numerator && denominator === flag.denominator,
  );
  if (index < 0) throw new RangeError(`No exact reading for ${flag.numerator}/${flag.denominator}.`);
  return index;
}

export function landing(step: Step, target: Flag): Landing {
  if (step.kind === 'fits' && target.kind === 'exact') {
    const [steps, lands] = COMMON_STEP.landings[positionIndex(target)][step.pieces - 1];
    return lands ? { kind: 'lands', steps } : { kind: 'straddles', short: steps };
  }
  // An unsnapped step or flag is never reported as an exact landing.
  return { kind: 'straddles', short: Math.floor(flagValue(target) / stepLength(step)) };
}

export function readStep(step: Step, flag: Flag): Reading {
  const unit = landing(step, UNIT_FLAG);
  const flagLanding = landing(step, flag);
  if (step.kind !== 'fits' || flag.kind !== 'exact' || flagLanding.kind !== 'lands') {
    return { unit, flag: flagLanding };
  }
  return {
    unit,
    flag: flagLanding,
    name: { steps: flagLanding.steps, pieces: step.pieces, simplest: flag },
  };
}

function flagCapture(pieces: number): number {
  return Math.min(0.03, 0.4 / pieces);
}

/** While dragging: the flag catches only on a mark of a step that fits 1. */
export function snapFlag(value: number, step: Step): Flag {
  requireFinite(value, 'Flag position');
  const clamped = clamp(value, MIN_LENGTH, LINE_END);
  if (step.kind === 'fits') {
    const mark = clamp(Math.round(clamped * step.pieces), 1, LINE_END * step.pieces);
    if (Math.abs(mark / step.pieces - clamped) <= flagCapture(step.pieces)) return exactFlag(mark, step.pieces);
  }
  return { kind: 'loose', value: clamped };
}

/** On release: the flag always comes to rest on an exact position. */
export function settleFlag(value: number, step: Step): ExactFlag {
  const caught = snapFlag(value, step);
  if (caught.kind === 'exact') return caught;
  let best = UNIT_FLAG;
  let bestDistance = Number.POSITIVE_INFINITY;
  for (let denominator = 1; denominator <= MAX_PIECES; denominator++) {
    const numerator = clamp(Math.round(caught.value * denominator), 1, LINE_END * denominator);
    const distance = Math.abs(numerator / denominator - caught.value);
    if (distance < bestDistance - 1e-12) {
      best = exactFlag(numerator, denominator);
      bestDistance = distance;
    }
  }
  return best;
}

function compareFlags(left: ExactFlag, right: ExactFlag): number {
  return left.numerator * right.denominator - right.numerator * left.denominator;
}

export const FLAG_POSITIONS: readonly ExactFlag[] = COMMON_STEP.positions.map(
  ({ numerator, denominator }) => exactFlag(numerator, denominator),
);

/**
 * Keyboard move for a resting flag. Coarse moves go to the next mark of the
 * current step (twelfths when the step misses 1); fine moves go to the
 * neighbouring exact position.
 */
export function shiftFlag(flag: ExactFlag, step: Step, direction: 1 | -1, fine: boolean): ExactFlag {
  if (fine) {
    const index = FLAG_POSITIONS.findIndex((position) => compareFlags(position, flag) === 0);
    return FLAG_POSITIONS[clamp(index + direction, 0, FLAG_POSITIONS.length - 1)];
  }
  const pieces = step.kind === 'fits' ? step.pieces : MAX_PIECES;
  const product = flag.numerator * pieces;
  const remainder = product % flag.denominator;
  const below = (product - remainder) / flag.denominator;
  const mark = direction > 0 ? below + 1 : remainder === 0 ? below - 1 : below;
  return exactFlag(clamp(mark, 1, LINE_END * pieces), pieces);
}

export function flagLabel(flag: ExactFlag): string {
  return flag.denominator === 1 ? String(flag.numerator) : `${flag.numerator}/${flag.denominator}`;
}
