import { expect, it } from 'vitest';
import { isCommonStepRows } from '../../content/number-theory/numbers-on-the-line/instruments/common-step/data';
import { parseFigureData } from '../figure-data';

it('rejects a malformed row in an emitted figure table', () => {
  const rows = [
    { numerator: 1, denominator: 2, landings: [[1, true], ['bad', false]] },
  ];
  expect(() => parseFigureData(JSON.stringify(rows), 'common-step', isCommonStepRows))
    .toThrow('Malformed generated common-step data. Run npm run build:figures.');
});
