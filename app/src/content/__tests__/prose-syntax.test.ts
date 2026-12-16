import { describe, expect, it } from 'vitest';
import { parseProse, prosePlainText } from '../prose-syntax';

describe('chapter prose syntax', () => {
  it('parses math, citation IDs, and chapter links without losing surrounding text', () => {
    expect(parseProse('The ratio is $\\sqrt{2}$ [@BEENKER_1982]; compare [[aperiodic/the-silver-ratio|the silver ratio]].'))
      .toEqual([
        { kind: 'text', value: 'The ratio is ' },
        { kind: 'math', tex: '\\sqrt{2}' },
        { kind: 'text', value: ' ' },
        { kind: 'cite', id: 'BEENKER_1982' },
        { kind: 'text', value: '; compare ' },
        { kind: 'chapter', book: 'aperiodic', chapter: 'the-silver-ratio', label: 'the silver ratio' },
        { kind: 'text', value: '.' },
      ]);
    expect(prosePlainText('The ratio is $\\sqrt{2}$ [@BEENKER_1982] [[aperiodic/the-silver-ratio]].'))
        .toBe('The ratio is \\sqrt{2}    .');
  });

  it('supports escaped dollars in plain prose', () => {
    expect(parseProse('It costs \\$5.')).toEqual([{ kind: 'text', value: 'It costs $5.' }]);
  });

  it.each([
    ['unclosed math', '$\\sqrt{2}'],
    ['empty math', '$$'],
    ['malformed citation id', '[@not-an-id]'],
    ['unknown reference id', '[@UNKNOWN_REF_ID]'],
    ['unclosed citation', '[@BEENKER_1982'],
    ['malformed chapter slug', '[[Aperiodic/the-silver-ratio]]'],
    ['unclosed chapter link', '[[aperiodic/the-silver-ratio'],
    ['empty chapter label', '[[aperiodic/the-silver-ratio| ]]'],
    ['unexpected chapter terminator', 'text ]]'],
  ])('rejects %s', (_description, text) => {
    expect(() => parseProse(text)).toThrow(SyntaxError);
  });
});
