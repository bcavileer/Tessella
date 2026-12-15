import { INITIAL_STATE, writePermalink } from '@/lib/permalink';
import type { TilingState } from '@/types/tiling';
import type { Book, BookChapter, BookFigure, BookPart } from './types';
import { BOOK_PATHS } from './books';
import { part1 } from './parts/part-1';
import { part2 } from './parts/part-2';
import { part3 } from './parts/part-3';
import { part4 } from './parts/part-4';
import { part5 } from './parts/part-5';

export const book1: Book = {
  title: 'Book I: The Euclidean Plane',
  description: 'How do simple local rules produce patterns that cover the plane?',
  parts: [part1, part2, part3, part4, part5],
};

export function getPart(number: number): BookPart | undefined {
  return book1.parts.find((part) => part.number === number);
}

export function getChapter(id: string): BookChapter | undefined {
  return book1.parts.flatMap((part) => part.chapters).find((chapter) => chapter.id === id);
}

export function isChapterAuthored(chapter: BookChapter): boolean {
  return (chapter.body?.length ?? 0) > 0;
}

export function nextAuthoredChapter(id: string): BookChapter | undefined {
  const chapters = book1.parts.flatMap((part) => part.chapters);
  const index = chapters.findIndex((chapter) => chapter.id === id);
  if (index < 0) return undefined;
  return chapters.slice(index + 1).find(isChapterAuthored);
}

export function figureToTilingState(figure: BookFigure): TilingState {
  const state = structuredClone(INITIAL_STATE);
  state.currentTiling = figure.tiling;
  state.patternParams = { ...state.patternParams, ...figure.patternParams };
  if (figure.rotation !== undefined) state.rotation = figure.rotation;
  if (figure.colorScheme !== undefined) state.colorScheme = figure.colorScheme;
  if (figure.zoomLevel !== undefined) state.zoomLevel = figure.zoomLevel;
  return state;
}

export function lensHref(
  path: typeof BOOK_PATHS.book1.explore | typeof BOOK_PATHS.book1.proof,
  state: TilingState,
  figureId?: string,
): string {
  return stateHref(path, state, figureId);
}

export function chaptersHref(state: TilingState, figureId?: string): string {
  return stateHref(BOOK_PATHS.book1.home, state, figureId);
}

export function partHref(partNumber: number): string {
  return `${BOOK_PATHS.book1.part}/${partNumber}`;
}

export function chapterHref(
  chapterId: string,
  state?: TilingState,
  figureId?: string,
): string {
  const path = `${BOOK_PATHS.book1.chapter}/${encodeURIComponent(chapterId)}`;
  if (!state) return path;
  return stateHref(path, state, figureId, true);
}

function stateHref(
  path: string,
  state: TilingState,
  figureId?: string,
  includeTiling = false,
): string {
  const url = new URL(path, 'https://tessella.invalid');
  if (figureId !== undefined) url.searchParams.set('figure', figureId);
  const permalink = writePermalink(url, state);
  if (includeTiling) permalink.searchParams.set('tiling', state.currentTiling);
  return path + permalink.search;
}
