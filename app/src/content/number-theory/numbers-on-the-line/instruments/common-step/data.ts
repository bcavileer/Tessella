import { hasExactKeys, isRecord, isSafeInteger, parseFigureData } from '@/lean/figure-data';
import type { Fraction } from '../number-line-types';

interface CommonStepRow extends Fraction {
  landings: readonly (readonly [number, boolean])[];
}

function isCommonStepRows(value: unknown): value is CommonStepRow[] {
  return Array.isArray(value) && value.every((row) =>
    isRecord(row) &&
    hasExactKeys(row, ['numerator', 'denominator', 'landings']) &&
    isSafeInteger(row.numerator) && row.numerator > 0 &&
    isSafeInteger(row.denominator) && row.denominator > 0 &&
    Array.isArray(row.landings) && row.landings.every((landing) =>
      Array.isArray(landing) && landing.length === 2 &&
      isSafeInteger(landing[0]) && typeof landing[1] === 'boolean'));
}

const emitted = import.meta.glob<string>(
  '../../../../../../../generated/figure-data/common-step.json',
  { eager: true, query: '?raw', import: 'default' },
);
const rows = parseFigureData(Object.values(emitted)[0], 'common-step', isCommonStepRows);

export const COMMON_STEP = {
  positions: rows.map(({ numerator, denominator }) => ({ numerator, denominator })),
  landings: rows.map(({ landings }) => landings),
};

export { isCommonStepRows };
