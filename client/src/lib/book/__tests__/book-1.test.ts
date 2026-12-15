import { describe, expect, it } from 'vitest';
import { readPermalink } from '@/lib/permalink';
import { chapterHref, chaptersHref, figureToTilingState, getChapter, lensHref, partHref } from '../book-1';
import { BOOK_PATHS } from '../books';

function getFigure(chapterId: string) {
  const figure = getChapter(chapterId)?.figure;
  if (!figure) throw new Error(`Missing figure for chapter ${chapterId}`);
  return figure;
}

describe('Book 1', () => {
  it('builds Part and Chapter routes and preserves a pinned figure state', () => {
    expect(partHref(3)).toBe('/book-1/part/3');
    expect(chapterHref('3.2')).toBe('/book-1/chapter/3.2');

    const state = figureToTilingState(getFigure('3.2'));
    state.patternParams.penroseType = 'P2';
    const chaptersUrl = new URL(chaptersHref(state, '3.2'), 'https://example.com');
    expect(chaptersUrl.pathname).toBe('/book-1');
    expect(chaptersUrl.searchParams.get('figure')).toBe('3.2');
    expect(readPermalink(chaptersUrl.search)).toEqual({ state, invalid: [] });

    const url = new URL(chapterHref('3.2', state, '3.2'), 'https://example.com');
    expect(url.pathname).toBe('/book-1/chapter/3.2');
    expect(url.searchParams.get('figure')).toBe('3.2');
    expect(readPermalink(url.search)).toEqual({ state, invalid: [] });
  });

  it.each([BOOK_PATHS.book1.explore, BOOK_PATHS.book1.proof] as const)('sends the live scene to %s without changing Reset to figure', (path) => {
    const figure = getFigure('3.5');
    const state = figureToTilingState(figure);
    state.zoomLevel = 2.5;
    state.panX = 120;
    state.patternParams.phasonX = 500;
    state.patternParams.phasonY = -300;

    const url = new URL(lensHref(path, state, '3.5'), 'https://example.com');
    expect(url.pathname).toBe(path);
    expect(url.searchParams.get('figure')).toBe('3.5');
    expect(readPermalink(url.search)).toEqual({ state, invalid: [] });
    expect(figureToTilingState(figure)).toMatchObject({
      zoomLevel: 1,
      panX: 0,
      patternParams: { phasonX: 0, phasonY: 0 },
    });
  });
});
