import { existsSync, readdirSync } from 'node:fs';
import path from 'node:path';
import { expect, it } from 'vitest';
import { BOOKS, SERIES } from '@/catalog/lookup';
import { markPath } from '../mark';

const publicRoot = path.resolve(import.meta.dirname, '../../../public');

const expected = [
  ...Object.keys(SERIES).map((slug) => ['series', slug] as const),
  ...BOOKS.map(({ slug }) => ['book', slug] as const),
].flatMap(([kind, slug]) => (['light', 'dark'] as const).map((theme) => markPath(kind, slug, theme)));

it.each(expected)('publishes %s', (file) => {
  expect(existsSync(path.join(publicRoot, file))).toBe(true);
});

it('publishes no mark without a series or book', () => {
  const published = readdirSync(path.join(publicRoot, 'marks')).map((name) => `marks/${name}`);
  expect(published.sort()).toEqual([...expected].sort());
});
