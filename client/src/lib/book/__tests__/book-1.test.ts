import { describe, expect, it } from 'vitest';
import { LEAN_SOURCE_MODULES } from '@/lib/lean-source';
import { readPermalink } from '@/lib/permalink';
import { getTiling } from '@/lib/tilings';
import {
  book1,
  chapterHref,
  chaptersHref,
  figureToTilingState,
  getChapter,
  isChapterAuthored,
  lensHref,
  nextAuthoredChapter,
  partHref,
} from '../book-1';
import { BOOK_PATHS } from '../books';
import type { BookChapter } from '../types';

const READY_CHAPTERS = [
  '1.1', '1.2', '1.3', '1.4', '1.5', '1.6', '1.7',
  '2.1', '2.2', '2.3', '2.5', '2.6', '2.7',
  '3.1', '3.2', '3.3', '3.4', '3.5', '3.6', '3.8', '3.10',
  '5.1', '5.2', '5.3', '5.4', '5.5',
];
const PROSE_ONLY_CHAPTERS = new Set(['2.5', '2.7', '3.10', '5.1', '5.4', '5.5']);
const BANNED_PHRASES = [
  'In this chapter',
  'we explore',
  'we will learn',
  'roadmap',
  'not started',
  'coming soon',
  'lesson to write',
  'tome',
  'You do:',
];
const PROOF_TIERS = ['Exact model', 'Runtime correspondence', 'Viewport verified'];
const VIEW_CONTROLS = ['tiling', 'rotation', 'colorScheme'];

const allChapters = book1.parts.flatMap((part) => part.chapters);

function requireChapter(id: string): BookChapter {
  const chapter = getChapter(id);
  if (!chapter) throw new Error(`Missing chapter ${id}`);
  return chapter;
}

function readerText(chapter: BookChapter): string[] {
  return [
    chapter.idea,
    ...(chapter.body ?? []),
    chapter.figure?.caption,
    chapter.instrument?.caption,
    chapter.fieldNote,
    chapter.proofBoundary?.proved,
    chapter.proofBoundary?.open,
    ...(chapter.proofBoundary?.leanLinks ?? []).map((link) => link.label),
    chapter.upcomingNote,
  ].filter((text): text is string => typeof text === 'string');
}

function bannedPhrasesIn(text: string): string[] {
  return BANNED_PHRASES.filter((phrase) => {
    const escaped = phrase.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
    return new RegExp(`(^|[^\\p{L}])${escaped}(?=$|[^\\p{L}])`, 'iu').test(text);
  });
}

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

  it('includes default hexagonal tiling when serializing chapter state', () => {
    const figure = getFigure('1.2');
    const state = figureToTilingState(figure);
    state.rotation = 33;

    const url = new URL(chapterHref('1.2', state, '1.2'), 'https://example.com');
    expect(url.searchParams.get('tiling')).toBe('hexagonal');
    expect(url.searchParams.get('rotation')).toBe('33');
    expect(url.searchParams.get('figure')).toBe('1.2');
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

describe('Book 1 chapter quality floor', () => {
  it('authors exactly the ready wave and gives every other chapter an upcoming note', () => {
    expect(allChapters.filter(isChapterAuthored).map(({ id }) => id)).toEqual(READY_CHAPTERS);
    for (const chapter of allChapters) {
      expect(isChapterAuthored(chapter) !== Boolean(chapter.upcomingNote), chapter.id).toBe(true);
    }
  });

  it('introduces every Part with its own substantial prose', () => {
    for (const part of book1.parts) {
      expect(part.intro.length, `Part ${part.number} intro`).toBeGreaterThanOrEqual(120);
      expect(part.intro, `Part ${part.number} intro`).not.toBe(book1.description);
      expect(bannedPhrasesIn(part.intro), `Part ${part.number} intro`).toEqual([]);
    }
  });

  it('sends every upcoming chapter to the next authored chapter, across Part boundaries', () => {
    expect(nextAuthoredChapter('2.4')?.id).toBe('2.5');
    expect(nextAuthoredChapter('3.9')?.id).toBe('3.10');
    expect(nextAuthoredChapter('4.1')?.id).toBe('5.1');
    expect(nextAuthoredChapter('5.5')).toBeUndefined();
  });

  it('pins a distinct initial state for every figure', () => {
    const states = allChapters
      .filter((chapter) => chapter.figure)
      .map((chapter) => JSON.stringify(figureToTilingState(chapter.figure!)));
    expect(new Set(states).size).toBe(states.length);
  });

  describe.each(book1.parts.map((part) => [part.number, part] as const))('Part %i', (_number, part) => {
    const ready = part.chapters.filter(({ id }) => READY_CHAPTERS.includes(id)).map(({ id }) => id);
    const upcoming = part.chapters.filter(({ id }) => !READY_CHAPTERS.includes(id)).map(({ id }) => id);

    it.each(ready.length > 0 ? ready : ['none'])('%s meets the prose floor', (id) => {
      if (id === 'none') return;
      const chapter = requireChapter(id);
      expect(chapter.idea?.length ?? 0, `${id} idea`).toBeGreaterThanOrEqual(40);
      expect(chapter.body?.length ?? 0, `${id} paragraph count`).toBeGreaterThanOrEqual(2);
      expect(chapter.body?.length ?? 0, `${id} paragraph count`).toBeLessThanOrEqual(4);
      for (const paragraph of chapter.body ?? []) {
        expect(paragraph.length, `${id}: ${paragraph.slice(0, 40)}`).toBeGreaterThanOrEqual(120);
      }
      expect(chapter.fieldNote?.length ?? 0, `${id} field note`).toBeGreaterThanOrEqual(60);
      expect(chapter.upcomingNote, `${id} upcoming note`).toBeUndefined();
      for (const text of readerText(chapter)) {
        expect(bannedPhrasesIn(text), `${id}: ${text.slice(0, 60)}`).toEqual([]);
      }
    });

    it.each(ready.length > 0 ? ready : ['none'])('%s states what is proved and what is open', (id) => {
      if (id === 'none') return;
      const boundary = requireChapter(id).proofBoundary;
      expect(boundary, `${id} proof boundary`).toBeDefined();
      expect(boundary!.proved.length, `${id} proved`).toBeGreaterThanOrEqual(60);
      expect(boundary!.open.length, `${id} open`).toBeGreaterThanOrEqual(60);
      const boundaryText = `${boundary!.proved} ${boundary!.open}`;
      for (const tier of PROOF_TIERS) {
        expect(boundaryText.includes(tier), `${id} addresses ${tier}`).toBe(true);
      }
      const publishedPaths = new Set(LEAN_SOURCE_MODULES.map((module) => module.path));
      for (const link of boundary!.leanLinks ?? []) {
        expect(publishedPaths.has(link.path), `${id}: ${link.path}`).toBe(true);
      }
    });

    it.each(ready.length > 0 ? ready : ['none'])('%s pins a figure that round-trips through the permalink', (id) => {
      if (id === 'none') return;
      const chapter = requireChapter(id);
      if (id === '1.1') {
        expect(chapter.instrument?.kind).toBe('square-grid-symmetry');
        expect(chapter.figure).toBeUndefined();
        return;
      }
      expect(chapter.instrument).toBeUndefined();
      if (PROSE_ONLY_CHAPTERS.has(id)) {
        expect(chapter.figure, `${id} is prose-only`).toBeUndefined();
        return;
      }
      const figure = chapter.figure;
      expect(figure, `${id} figure`).toBeDefined();
      const allowed = new Set([
        ...VIEW_CONTROLS,
        ...getTiling(figure!.tiling).controls.map((control) => control.key),
      ]);
      expect(figure!.controls.length, `${id} controls`).toBeGreaterThan(0);
      for (const control of figure!.controls) {
        expect(allowed.has(control), `${id}: ${control} on ${figure!.tiling}`).toBe(true);
      }
      const state = figureToTilingState(figure!);
      const url = new URL(chapterHref(id, state, id), 'https://example.com');
      expect(readPermalink(url.search)).toEqual({ state, invalid: [] });
    });

    it.each(upcoming.length > 0 ? upcoming : ['none'])('%s has a single-sentence upcoming note', (id) => {
      if (id === 'none') return;
      const chapter = requireChapter(id);
      expect(chapter.upcomingNote, `${id} upcoming note`).toMatch(/^[^.!?]+[.!?]$/);
      expect(chapter.body, `${id} body`).toBeUndefined();
      expect(chapter.figure, `${id} figure`).toBeUndefined();
      expect(chapter.instrument, `${id} instrument`).toBeUndefined();
      expect(chapter.proofBoundary, `${id} proof boundary`).toBeUndefined();
      expect(bannedPhrasesIn(chapter.upcomingNote ?? ''), id).toEqual([]);
    });
  });
});
