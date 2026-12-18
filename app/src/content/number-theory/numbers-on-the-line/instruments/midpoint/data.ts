import {
  hasExactKeys,
  isFractionRecord,
  isRecord,
  parseFigureData,
} from '@/lean/figure-data';
import type { Fraction } from '../number-line-types';

interface MidpointRow extends Fraction {
  midpoints: Fraction[];
}

function isMidpointRows(value: unknown): value is MidpointRow[] {
  return Array.isArray(value) && value.length > 0 && value.every((row) =>
    isRecord(row) &&
    hasExactKeys(row, ['numerator', 'denominator', 'midpoints']) &&
    isFractionRecord(row) &&
    Array.isArray(row.midpoints) &&
    row.midpoints.length === value.length &&
    row.midpoints.every(isFractionRecord));
}

const emitted = import.meta.glob<string>(
  '../../../../../../../generated/figure-data/midpoint.json',
  { eager: true, query: '?raw', import: 'default' },
);
const rows = parseFigureData(Object.values(emitted)[0], 'midpoint', isMidpointRows);

export const MIDPOINT = {
  endpoints: rows.map(({ numerator, denominator }) => ({ numerator, denominator })),
  midpoints: rows.map(({ midpoints }) => midpoints),
};

export { isMidpointRows };
