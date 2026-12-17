import type { Series } from '../types';
import { numbersOnTheLine } from './numbers-on-the-line/book';

export const numberTheory: Series = {
  title: 'Number Theory',
  description: 'Integers, rational arithmetic, and the structure of irrational numbers.',
  mscPrefixes: ['11'],
  books: { 'numbers-on-the-line': numbersOnTheLine },
};
