// Model for the midpoint figure. Endpoints rest on a fixed set of fractions in
// [0, 1]; their midpoints are read from the Lean-generated table.
import { MIDPOINT } from './data';
import { fractionLabel, fractionValue } from '../number-line-types';
import type { Fraction } from '../number-line-types';

export const ENDPOINTS: readonly Fraction[] = MIDPOINT.endpoints;

export interface MidpointReading {
  low: Fraction;
  high: Fraction;
  midpoint: Fraction;
  marked: boolean;
}

/** Nearest endpoint to `value`, skipping `other` so the two endpoints stay distinct. */
export function nearestEndpoint(value: number, other: number): number {
  let best = -1;
  for (let index = 0; index < ENDPOINTS.length; index++) {
    if (index === other) continue;
    if (best < 0 || Math.abs(fractionValue(ENDPOINTS[index]) - value) < Math.abs(fractionValue(ENDPOINTS[best]) - value)) {
      best = index;
    }
  }
  return best;
}

/** Next endpoint in `direction`, skipping `other`; stays put at either end. */
export function shiftEndpoint(index: number, direction: 1 | -1, other: number): number {
  let next = index + direction;
  if (next === other) next += direction;
  return next < 0 || next >= ENDPOINTS.length ? index : next;
}

export function readMidpoint(first: number, second: number): MidpointReading {
  const [lowIndex, highIndex] = first < second ? [first, second] : [second, first];
  const midpoint = MIDPOINT.midpoints[lowIndex][highIndex];
  return {
    low: ENDPOINTS[lowIndex],
    high: ENDPOINTS[highIndex],
    midpoint,
    marked: ENDPOINTS.some((point) => fractionLabel(point) === fractionLabel(midpoint)),
  };
}
