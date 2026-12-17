import { readFileSync } from 'node:fs';
import path from 'node:path';
import { describe, expect, it } from 'vitest';
import { MSC_AREAS, MSC_CODES, MSC_SUBJECTS } from '../msc';

const mscCsvPath = path.resolve(import.meta.dirname, '../../../../references/MSC_2020.csv');

function unquote(cell: string): string {
  const trimmed = cell.trim();
  return trimmed.startsWith('"') && trimmed.endsWith('"')
    ? trimmed.slice(1, -1).replace(/""/g, '"')
    : trimmed;
}

function loadMscTable(): Map<string, string> {
  const raw = readFileSync(mscCsvPath, 'utf8');
  const table = new Map<string, string>();
  for (const line of raw.split(/\r?\n/).slice(1)) {
    if (!line.trim()) continue;
    const [rawCode, rawText] = line.split('\t');
    if (rawCode && rawText) {
      table.set(unquote(rawCode), unquote(rawText));
    }
  }
  return table;
}

describe('MSC2020 catalog against references/MSC_2020.csv', () => {
  const table = loadMscTable();

  it.each(Object.entries(MSC_AREAS))('area %s matches references/MSC_2020.csv verbatim', (code, text) => {
    expect(table.get(code)).toBe(text);
  });

  it.each(MSC_CODES)('subject %s matches references/MSC_2020.csv verbatim', (code) => {
    expect(table.get(code)).toBe(MSC_SUBJECTS[code].officialText);
  });
});
