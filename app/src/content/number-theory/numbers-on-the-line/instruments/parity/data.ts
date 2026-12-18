import { hasExactKeys, isRecord, isSafeInteger, parseFigureData } from '@/lean/figure-data';
import type { ParityReading } from '../number-line-types';

function isParityRows(value: unknown): value is ParityReading[] {
  return Array.isArray(value) && value.length > 0 && value.every((row) =>
    isRecord(row) &&
    hasExactKeys(row, ['count', 'even', 'square', 'twiceSquare']) &&
    isSafeInteger(row.count) && row.count > 0 &&
    typeof row.even === 'boolean' &&
    isSafeInteger(row.square) &&
    isSafeInteger(row.twiceSquare));
}

const emitted = import.meta.glob<string>(
  '../../../../../../../generated/figure-data/parity.json',
  { eager: true, query: '?raw', import: 'default' },
);

export const PARITY = parseFigureData(Object.values(emitted)[0], 'parity', isParityRows);

export { isParityRows };
