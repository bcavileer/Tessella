import { describe, expect, it } from 'vitest';
import katex from 'katex';
import { REFERENCES } from '@/content/references';
import { parseProse, prosePlainText } from '@/content/prose-syntax';
import { LEAN_SOURCE_MODULES } from '@/proof/lean-source';
import { getTiling } from '@/tilings/generate/registry';
import { readPermalink } from '@/tilings/scene/permalink';
import {
  BOOKS,
  SERIES,
  bookChapters,
  bookParts,
  booksBySelection,
  chapterFromPath,
  classificationCodes,
  figureToTilingState,
  getActiveMscAreas,
  getActiveMscCodes,
  getBook,
  getBooksByMsc,
  getChapter,
  getPart,
  getRelatedActiveMscCodes,
  instrumentFromPath,
  isAuthored,
  nextAuthoredChapter,
  parseMscSelection,
  resolveFigureRef,
  searchActiveMsc,
  searchBooks,
  type ChapterEntry,
} from '../lookup';
import { chapterHref, instrumentHref, partHref } from '../routes';

const BANNED_PHRASES = [
  'In this chapter', 'we explore', 'we will learn', 'roadmap', 'not started',
  'coming soon', 'lesson to write', 'tome', 'You do:',
  'Tessella has its own list', 'Tessella’s own claims', 'rather than a matter of opinion',
  'What Tessella has proved',
];
const PROOF_TIERS = ['Exact model', 'Runtime correspondence'];
const VIEW_CONTROLS = ['tiling', 'rotation', 'colorScheme'];

const chapters = BOOKS.flatMap(({ slug, book }) => bookChapters(book).map((entry) => ({ slug, entry })));
const authored = chapters.filter(({ entry }) => isAuthored(entry.chapter));
const upcoming = chapters.filter(({ entry }) => !isAuthored(entry.chapter));

function readerText({ chapter }: ChapterEntry): string[] {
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

describe('catalog structure', () => {
  it('numbers books within their series and parts and chapters by position', () => {
    expect(BOOKS.map(({ slug, label }) => [slug, label])).toEqual([
      ['numbers-on-the-line', 'Number Theory I'],
      ['periodic', 'Geometry I'],
      ['aperiodic', 'Geometry II'],
      ['e8', 'Geometry III'],
      ['proof-and-verification', 'Foundations, Logic & Verification I'],
    ]);
    const periodic = getBook('periodic')!.book;
    expect(bookParts(periodic).map((part) => part.number)).toEqual([1, 2]);
    expect(bookChapters(periodic)[0].number).toBe('1.1');
    expect(bookChapters(periodic)[0].name).toBe(Object.keys(Object.values(periodic.parts)[0].chapters)[0]);
    expect(bookChapters(getBook('proof-and-verification')!.book).map(({ name }) => name)).toEqual([
      'what-a-proof-checker-does',
      'exact-numbers',
      'exact-models-and-runtime-correspondence',
      'machine-proofs-in-history',
    ]);
    expect(bookChapters(getBook('aperiodic')!.book).at(-1)?.name).toBe('still-unsolved');
    expect(bookChapters(getBook('numbers-on-the-line')!.book).map(({ name }) => name)).toEqual([
      'rational-numbers',
      'no-next-fraction',
      'the-diagonal-of-a-square',
      'missing-by-one',
      'no-step-fits-the-diagonal',
    ]);
  });

  it('keeps every series populated and book slugs unique', () => {
    for (const [slug, series] of Object.entries(SERIES)) {
      expect(Object.keys(series.books).length, series.title).toBeGreaterThan(0);
      for (const { book } of BOOKS.filter((entry) => entry.series === series)) {
        const matches = Object.entries(SERIES)
          .flatMap(([candidateSlug, candidate]) =>
            candidate.mscPrefixes
              .filter((prefix) => book.msc.primary.startsWith(prefix))
              .map((prefix) => ({ candidateSlug, prefix })),
          )
          .sort((left, right) => right.prefix.length - left.prefix.length);
        expect(matches[0]?.candidateSlug, `${book.title} (${book.msc.primary})`).toBe(slug);
      }
    }
    expect(new Set(BOOKS.map(({ slug }) => slug)).size).toBe(BOOKS.length);
  });

  it('gives each book parts or an instrument', () => {
    for (const { slug, book } of BOOKS) {
      expect(bookParts(book).length > 0 || (book.instruments?.length ?? 0) > 0, slug).toBe(true);
    }
  });

  it('finds the next authored chapter in reading order', () => {
    const all = bookChapters(getBook('aperiodic')!.book);
    const first = all.findIndex(({ chapter }) => isAuthored(chapter));
    const next = all.slice(first + 1).find(({ chapter }) => isAuthored(chapter));
    expect(nextAuthoredChapter('aperiodic', all[first].name)?.name).toBe(next?.name);
    expect(nextAuthoredChapter('missing', 'x')).toBeUndefined();
  });

  it('recognises only real chapter paths for Lean-source returns', () => {
    const { slug, entry } = chapters[0];
    expect(chapterFromPath(chapterHref(slug, entry.name))?.chapter.name).toBe(entry.name);
    expect(chapterFromPath(`/books/${slug}/chapters/nope`)).toBeUndefined();
    expect(chapterFromPath(`${chapterHref(slug, entry.name)}/extra`)).toBeUndefined();
    expect(chapterFromPath(`/books/${slug}`)).toBeUndefined();
  });
});

describe('routes and pinned figures', () => {
  const pinned = authored.find(({ entry }) => entry.chapter.figure)!;
  const { slug, entry } = pinned;

  it('builds part and chapter paths from names', () => {
    const part = entry.part;
    expect(partHref(slug, part.key)).toBe(`/books/${slug}/parts/${part.key}`);
    expect(getPart(slug, part.key)?.number).toBe(part.number);
    expect(chapterHref(slug, entry.name)).toBe(`/books/${slug}/chapters/${entry.name}`);
  });

  it('round-trips a pinned figure through chapter and Workbench links', () => {
    const state = figureToTilingState(entry.chapter.figure!);
    const chapterUrl = new URL(chapterHref(slug, entry.name, state, entry.name), 'https://example.com');
    expect(chapterUrl.searchParams.get('figure')).toBe(entry.name);
    expect(readPermalink(chapterUrl.search)).toEqual({ state, invalid: [] });

    const url = new URL(
      instrumentHref('tiling-workbench', state, { book: slug, figure: entry.name }),
      'https://example.com',
    );
    expect(url.pathname).toBe('/instruments/tiling-workbench');
    expect(url.searchParams.get('book')).toBe(slug);
    expect(readPermalink(url.search)).toEqual({ state, invalid: [] });
    expect(resolveFigureRef(url.search).chapter?.name).toBe(entry.name);
  });

  it('keeps moved proof-book figures available in the Workbench', () => {
    const bookSlug = 'proof-and-verification';
    const proofBook = getBook(bookSlug)!;
    const figures = bookChapters(proofBook.book).filter(({ chapter }) => chapter.figure);

    for (const { name, chapter } of figures) {
      const state = figureToTilingState(chapter.figure!);
      const url = new URL(
        instrumentHref('tiling-workbench', state, { book: bookSlug, figure: name }),
        'https://example.com',
      );
      expect(instrumentFromPath(url.pathname)).toBe('tiling-workbench');
      expect(resolveFigureRef(url.search).chapter?.name).toBe(name);
    }
  });

  it('builds standalone instrument routes with optional book context', () => {
    const href = instrumentHref('e8-explorer', undefined, { book: 'e8' });
    expect(href).toBe('/instruments/e8-explorer?book=e8');
    expect(instrumentFromPath('/instruments/e8-explorer')).toBe('e8-explorer');
    expect(instrumentFromPath('/instruments/not-an-instrument')).toBeUndefined();
    expect(instrumentFromPath('/books/e8/instruments/explorer')).toBeUndefined();
    expect(instrumentHref('600-cell-sections', undefined, { book: 'e8' }))
      .toBe('/instruments/600-cell-sections?book=e8');
    expect(instrumentFromPath('/instruments/600-cell-sections')).toBe('600-cell-sections');
  });

  it('ignores figure references that name no pinned figure', () => {
    expect(resolveFigureRef(`?figure=${entry.name}`)).toEqual({});
    const unpinned = { book: getBook(slug) };
    expect(resolveFigureRef(`?book=${slug}&figure=nope`)).toEqual(unpinned);
    expect(resolveFigureRef(`?book=${slug}`)).toEqual(unpinned);
    const bare = chapters.find(({ entry: candidate }) => !candidate.chapter.figure)!;
    expect(resolveFigureRef(`?book=${bare.slug}&figure=${bare.entry.name}`)).toEqual({ book: getBook(bare.slug) });
  });

  it('resolves a figure on a page whose path already names the book', () => {
    expect(resolveFigureRef(`?figure=${entry.name}`, slug).chapter?.name).toBe(entry.name);
    expect(resolveFigureRef(`?figure=${entry.name}`)).toEqual({});
    expect(resolveFigureRef(`?book=${slug}&figure=${entry.name}`, 'missing').chapter?.name).toBe(entry.name);
  });
});

describe('MSC2020 subject graph', () => {
  it('filters non-exclusively and publishes no unused codes', () => {
    for (const code of getActiveMscCodes()) expect(getBooksByMsc(code).length, code).toBeGreaterThan(0);
    expect(getBooksByMsc('52C23').map(({ slug }) => slug)).toEqual(['aperiodic', 'e8']);
    expect(getBooksByMsc('11J72').map(({ slug }) => slug)).toEqual(['numbers-on-the-line']);
    expect(getBooksByMsc('11A05').map(({ slug }) => slug)).toEqual(['numbers-on-the-line']);
    expect(getBooksByMsc('17B22').map(({ slug }) => slug)).toEqual(['e8']);
    expect(getActiveMscCodes()).not.toContain('37B15');
    expect(getRelatedActiveMscCodes('52C20')).toContain('52C23');
    expect(classificationCodes(BOOKS[0].book.msc)).toContain(BOOKS[0].book.msc.primary);
  });

  it('groups only active codes by area, with book counts', () => {
    const areas = getActiveMscAreas();
    expect(areas.map(({ area }) => area)).toEqual([...areas.map(({ area }) => area)].sort());
    expect(areas.flatMap(({ codes }) => codes.map(({ code }) => code)).sort())
      .toEqual([...getActiveMscCodes()].sort());
    const discrete = areas.find(({ area }) => area === '52-XX')!;
    expect(discrete.codes.map(({ code }) => code)).toContain('52C23');
    expect(discrete.bookCount).toBe(booksBySelection('52-XX').length);
    expect(areas.some(({ area }) => area === '37-XX')).toBe(false);
  });

  it('filters by a whole area or a single code', () => {
    expect(booksBySelection(null)).toBe(BOOKS);
    expect(booksBySelection('52C23').map(({ slug }) => slug)).toEqual(['aperiodic', 'e8']);
    expect(booksBySelection('52-XX').map(({ slug }) => slug)).toEqual(
      BOOKS.filter(({ book }) => classificationCodes(book.msc).some((code) => code.startsWith('52'))).map(({ slug }) => slug),
    );
    expect(booksBySelection('17-XX').map(({ slug }) => slug)).toEqual(['e8']);
  });

  it('accepts only active codes and areas from ?msc=', () => {
    expect(parseMscSelection('?msc=52C23')).toBe('52C23');
    expect(parseMscSelection('?msc=52-XX')).toBe('52-XX');
    expect(parseMscSelection('?msc=37B15')).toBeNull();
    expect(parseMscSelection('?msc=37-XX')).toBeNull();
    expect(parseMscSelection('?msc=nope')).toBeNull();
    expect(parseMscSelection('')).toBeNull();
  });

  it('searches code, short label, official text and area name', () => {
    const codes = (query: string) => searchActiveMsc(query).flatMap(({ codes }) => codes.map(({ code }) => code));
    expect(searchActiveMsc('')).toEqual(getActiveMscAreas());
    expect(codes('52c23')).toEqual(['52C23']);
    expect(codes('quasicrystals')).toContain('52C23');
    expect(codes('root systems')).toContain('17B22');
    expect(codes('  group theory ')).toEqual(getActiveMscAreas().find(({ area }) => area === '20-XX')!.codes.map(({ code }) => code));
    expect(searchActiveMsc('zzzz')).toEqual([]);
  });
});

describe('searchBooks', () => {
  it('returns every book for an empty query', () => {
    expect(searchBooks('  ')).toEqual(BOOKS);
  });

  it('matches title, series and MSC code words together, ignoring case', () => {
    expect(searchBooks('aperiodic').map(({ slug }) => slug)).toContain('aperiodic');
    expect(searchBooks('GEOMETRY e8').map(({ slug }) => slug)).toEqual(['e8']);
    expect(searchBooks('52C23').map(({ slug }) => slug)).toContain('aperiodic');
    expect(searchBooks('aperiodic nonsense')).toEqual([]);
  });
});

describe('chapter quality floor', () => {
  it('resolves every inline math, citation, and chapter-link token', () => {
    for (const { entry } of chapters) {
      for (const text of readerText(entry)) {
        for (const token of parseProse(text)) {
          if (token.kind === 'math') {
            expect(() => katex.renderToString(token.tex, {
              output: 'htmlAndMathml',
              strict: 'error',
              throwOnError: true,
            })).not.toThrow();
          } else if (token.kind === 'cite') {
            expect(Object.hasOwn(REFERENCES, token.id), token.id).toBe(true);
            expect(entry.chapter.sources?.some((source) => source.id === token.id), token.id).toBe(true);
          } else if (token.kind === 'chapter') {
            expect(getChapter(token.book, token.chapter), `${token.book}/${token.chapter}`).toBeDefined();
          }
        }
      }
    }
  });

  it('keeps reference IDs unique and aligned with the shared registry', () => {
    const ids = Object.values(REFERENCES).map((source) => source.id);
    expect(new Set(ids).size).toBe(ids.length);
    for (const [id, source] of Object.entries(REFERENCES)) expect(source.id).toBe(id);
    for (const { entry } of chapters) {
      for (const source of entry.chapter.sources ?? []) expect(REFERENCES[source.id]).toBe(source);
    }
  });

  it('cites sources for dated claims', () => {
    const datedYear = /\b(?:1[5-9]\d{2}|20\d{2})\b/;
    for (const { entry } of authored) {
      const hasDatedClaim = readerText(entry).some((text) => datedYear.test(text));
      if (!hasDatedClaim) continue;
      expect(entry.chapter.sources?.length ?? 0, entry.name).toBeGreaterThan(0);
      for (const source of entry.chapter.sources ?? []) {
        expect(source.citation.length, entry.name).toBeGreaterThan(10);
        expect(new URL(source.url).protocol, source.url).toBe('https:');
      }
    }
  });

  it('keeps chapter names unique within a book', () => {
    for (const { book, slug } of BOOKS) {
      const names = bookChapters(book).map((entry) => entry.name);
      expect(new Set(names).size, slug).toBe(names.length);
    }
  });

  it('pins a distinct initial state for every figure', () => {
    const states = authored
      .filter(({ entry }) => entry.chapter.figure)
      .map(({ entry }) => JSON.stringify(figureToTilingState(entry.chapter.figure!)));
    expect(new Set(states).size).toBe(states.length);
  });

  it('introduces every part with its own prose', () => {
    for (const { slug, book } of BOOKS) {
      for (const { key, part } of bookParts(book)) {
        expect(part.intro.length, `${slug}/${key}`).toBeGreaterThanOrEqual(60);
        expect(bannedPhrasesIn(part.intro), `${slug}/${key}`).toEqual([]);
      }
    }
  });

  describe.each(authored.map(({ slug, entry }) => [`${slug}/${entry.name}`, slug, entry] as const))('%s', (_label, slug, entry) => {
    const { chapter } = entry;

    it('meets the prose floor', () => {
      expect(chapter.idea?.length ?? 0).toBeGreaterThanOrEqual(40);
      expect(chapter.body?.length ?? 0).toBeGreaterThanOrEqual(2);
      expect(chapter.body?.length ?? 0).toBeLessThanOrEqual(4);
      for (const paragraph of chapter.body ?? []) {
        expect(prosePlainText(paragraph).length, paragraph.slice(0, 40)).toBeGreaterThanOrEqual(120);
      }
      expect(chapter.fieldNote?.length ?? 0).toBeGreaterThanOrEqual(60);
      expect(chapter.upcomingNote).toBeUndefined();
      for (const text of readerText(entry)) expect(bannedPhrasesIn(text), text.slice(0, 60)).toEqual([]);
    });

    it('does not refer to other chapters by number', () => {
      for (const text of readerText(entry)) expect(text, text.slice(0, 60)).not.toMatch(/\b[Cc]hapters? \d+\.\d+/);
    });

    it('states what is proved and what is open', () => {
      const boundary = chapter.proofBoundary;
      expect(boundary).toBeDefined();
      expect(boundary!.proved.length).toBeGreaterThanOrEqual(60);
      expect(boundary!.open.length).toBeGreaterThanOrEqual(60);
      const text = `${boundary!.proved} ${boundary!.open}`;
      expect(PROOF_TIERS.some((tier) => text.includes(tier))).toBe(true);
      const published = new Set(LEAN_SOURCE_MODULES.map((module) => module.path));
      for (const link of boundary!.leanLinks ?? []) expect(published.has(link.path), link.path).toBe(true);
    });

    it('pins a figure that round-trips through the permalink', () => {
      if (!chapter.figure) return;
      const allowed = new Set<string>([...VIEW_CONTROLS, ...getTiling(chapter.figure.tiling).controls.map((control) => control.key)]);
      expect(chapter.figure.controls.length).toBeGreaterThan(0);
      for (const control of chapter.figure.controls) expect(allowed.has(control), control).toBe(true);
      const state = figureToTilingState(chapter.figure);
      const url = new URL(chapterHref(slug, entry.name, state, entry.name), 'https://example.com');
      expect(readPermalink(url.search)).toEqual({ state, invalid: [] });
    });
  });

  describe.each(upcoming.map(({ slug, entry }) => [`${slug}/${entry.name}`, entry] as const))('%s (upcoming)', (_label, entry) => {
    it('is a single-sentence note with nothing else', () => {
      const { chapter } = entry;
      expect(chapter.upcomingNote).toMatch(/^[^.!?]+[.!?]$/);
      expect(chapter.body).toBeUndefined();
      expect(chapter.figure).toBeUndefined();
      expect(chapter.instrument).toBeUndefined();
      expect(chapter.proofBoundary).toBeUndefined();
      expect(bannedPhrasesIn(chapter.upcomingNote ?? '')).toEqual([]);
    });
  });
});
