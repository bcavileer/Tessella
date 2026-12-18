import { hasExactKeys, isRecord, isSafeInteger, parseFigureData } from '@/lean/figure-data';
import type { Approximation } from '../number-line-types';

function isApproximationRows(value: unknown): value is Approximation[] {
  return Array.isArray(value) && value.length > 0 && value.every((row) =>
    isRecord(row) &&
    hasExactKeys(row, ['p', 'q', 'square', 'diagonalSquare', 'difference']) &&
    isSafeInteger(row.p) && row.p > 0 &&
    isSafeInteger(row.q) && row.q > 0 &&
    isSafeInteger(row.square) &&
    isSafeInteger(row.diagonalSquare) &&
    isSafeInteger(row.difference));
}

const emitted = import.meta.glob<string>(
  '../../../../../../../generated/figure-data/near-misses.json',
  { eager: true, query: '?raw', import: 'default' },
);

export const APPROXIMATIONS = parseFigureData(
  Object.values(emitted)[0],
  'near-misses',
  isApproximationRows,
);

export { isApproximationRows };
