import { writePermalink } from '@/tilings/scene/permalink';
import type { InstrumentSlug } from '@/content/types';
import type { TilingState } from '@/tilings/scene/state';

export const SHARED_PATHS = {
  index: '/',
  proof: '/proofs',
} as const;

interface LinkOptions {
  book?: string;
  figure?: string;
  includeTiling?: boolean;
}

export function stateHref(path: string, state: TilingState, options: LinkOptions = {}): string {
  const url = new URL(path, 'https://tessella.invalid');
  if (options.book !== undefined) url.searchParams.set('book', options.book);
  if (options.figure !== undefined) url.searchParams.set('figure', options.figure);
  const permalink = writePermalink(url, state);
  if (options.includeTiling) permalink.searchParams.set('tiling', state.currentTiling);
  return path + permalink.search;
}

const bookPath = (book: string) => `/books/${encodeURIComponent(book)}`;

export function bookHref(book: string, state?: TilingState, figure?: string): string {
  return state ? stateHref(bookPath(book), state, { figure }) : bookPath(book);
}

export function partHref(book: string, part: string): string {
  return `${bookPath(book)}/parts/${encodeURIComponent(part)}`;
}

export function chapterHref(book: string, chapter: string, state?: TilingState, figure?: string): string {
  const path = `${bookPath(book)}/chapters/${encodeURIComponent(chapter)}`;
  return state ? stateHref(path, state, { figure, includeTiling: true }) : path;
}

export function instrumentHref(
  instrument: InstrumentSlug,
  state?: TilingState,
  options: Pick<LinkOptions, 'book' | 'figure'> = {},
): string {
  const path = `/instruments/${encodeURIComponent(instrument)}`;
  if (state) return stateHref(path, state, options);
  const query = new URLSearchParams();
  if (options.book !== undefined) query.set('book', options.book);
  if (options.figure !== undefined) query.set('figure', options.figure);
  return query.size > 0 ? `${path}?${query}` : path;
}
