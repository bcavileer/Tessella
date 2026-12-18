import { describe, expect, it } from 'vitest';
import { ENDPOINTS, nearestEndpoint, readMidpoint, shiftEndpoint } from '../model';
import { fractionLabel } from '../../number-line-types';

const indexOf = (label: string) => ENDPOINTS.findIndex((point) => fractionLabel(point) === label);

describe('midpoint model', () => {
  it('snaps to the nearest mark but never onto the other endpoint', () => {
    expect(fractionLabel(ENDPOINTS[nearestEndpoint(0.34, -1)])).toBe('1/3');
    expect(fractionLabel(ENDPOINTS[nearestEndpoint(0.34, indexOf('1/3'))])).toBe('3/8');
  });

  it('steps over the other endpoint and stops at either end of the line', () => {
    expect(shiftEndpoint(indexOf('1/3'), 1, indexOf('3/8'))).toBe(indexOf('2/5'));
    expect(shiftEndpoint(0, -1, 5)).toBe(0);
    expect(shiftEndpoint(ENDPOINTS.length - 2, 1, ENDPOINTS.length - 1)).toBe(ENDPOINTS.length - 2);
  });

  it('reads the midpoint in either order and tells whether a mark names it', () => {
    const unmarked = readMidpoint(indexOf('1/2'), indexOf('1/3'));
    expect([unmarked.low, unmarked.high, unmarked.midpoint].map(fractionLabel)).toEqual(['1/3', '1/2', '5/12']);
    expect(unmarked.marked).toBe(false);
    const marked = readMidpoint(indexOf('0'), indexOf('1'));
    expect(fractionLabel(marked.midpoint)).toBe('1/2');
    expect(marked.marked).toBe(true);
  });
});
