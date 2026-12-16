import { describe, expect, it } from 'vitest';
import {
  MSC_AREAS,
  MSC_CODES,
  MSC_SUBJECTS,
  formatMscText,
  getRelatedMscCodes,
  isMscArea,
  isMscCode,
  mscAreaLabel,
} from '../msc';

describe('MSC2020 subject taxonomy', () => {
  it('tells codes from areas and names areas', () => {
    expect(isMscCode('52C23')).toBe(true);
    expect(isMscCode('52-XX')).toBe(false);
    expect(isMscArea('52-XX')).toBe(true);
    expect(isMscArea('toString')).toBe(false);
    expect(mscAreaLabel('52-XX')).toBe('Convex and discrete geometry');
    for (const area of Object.keys(MSC_AREAS)) expect(area).toMatch(/^\d\d-XX$/);
  });

  it('keeps MSC2020 subject references and area links well-formed', () => {
    for (const code of MSC_CODES) {
      const subject = MSC_SUBJECTS[code];
      expect(subject.code).toBe(code);
      expect(MSC_AREAS[subject.area]).toBeDefined();
      expect(formatMscText(subject.officialText)).not.toContain('\\(');
      for (const related of getRelatedMscCodes(code)) {
        expect(related).not.toBe(code);
        expect(MSC_SUBJECTS[related]).toBeDefined();
      }
    }
  });
});
