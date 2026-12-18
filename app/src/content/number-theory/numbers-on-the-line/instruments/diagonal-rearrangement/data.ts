import { hasExactKeys, isRecord, isSafeInteger, parseFigureData } from '@/lean/figure-data';
import type { GridPoint, GridTriangle } from '../number-line-types';

interface DiagonalRow {
  initial: GridTriangle[];
  final: GridTriangle[];
  square: GridPoint[];
}

function isGridPoint(value: unknown): value is GridPoint {
  return Array.isArray(value) && value.length === 2 &&
    isSafeInteger(value[0]) && isSafeInteger(value[1]);
}

function isGridTriangle(value: unknown): value is GridTriangle {
  return Array.isArray(value) && value.length === 3 && value.every(isGridPoint);
}

function isDiagonalRows(value: unknown): value is DiagonalRow[] {
  return Array.isArray(value) && value.length === 1 && value.every((row) =>
    isRecord(row) &&
    hasExactKeys(row, ['initial', 'final', 'square']) &&
    Array.isArray(row.initial) && row.initial.length === 4 && row.initial.every(isGridTriangle) &&
    Array.isArray(row.final) && row.final.length === 4 && row.final.every(isGridTriangle) &&
    Array.isArray(row.square) && row.square.length === 4 && row.square.every(isGridPoint));
}

const emitted = import.meta.glob<string>(
  '../../../../../../../generated/figure-data/diagonal-rearrangement.json',
  { eager: true, query: '?raw', import: 'default' },
);
const [data] = parseFigureData(Object.values(emitted)[0], 'diagonal-rearrangement', isDiagonalRows);

export const DIAGONAL = data;

export { isDiagonalRows };
