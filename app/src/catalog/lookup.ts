import { foundations } from '@/content/foundations/series';
import { geometry } from '@/content/geometry/series';
import { numberTheory } from '@/content/number-theory/series';
import { INSTRUMENTS } from '@/content/instruments';
import {
  MSC_AREAS,
  formatMscText,
  getMscSubject,
  getRelatedMscCodes,
  isMscArea,
  isMscCode,
  mscAreaLabel,
  type MscAreaCode,
  type MscCode,
  type MscSelection,
} from '@/content/msc';
import type { Book, Chapter, Figure, InstrumentSlug, MscClassification, Part, Series } from '@/content/types';
import { INITIAL_STATE, type TilingState } from '@/tilings/scene/state';

/** In reading order: the gentlest introduction first. */
export const SERIES = { 'number-theory': numberTheory, geometry, foundations } satisfies Record<string, Series>;

const ROMAN = ['I', 'II', 'III', 'IV', 'V', 'VI', 'VII', 'VIII', 'IX', 'X'];

export interface BookEntry {
  slug: string;
  /** "Geometry I": the series title and the book's position in it. */
  label: string;
  series: Series;
  book: Book;
}

export interface PartEntry {
  key: string;
  number: number;
  part: Part;
}

export interface ChapterEntry {
  name: string;
  /** "1.1": part number and position in the part. */
  number: string;
  part: PartEntry;
  chapter: Chapter;
}

export const BOOKS: readonly BookEntry[] = Object.values(SERIES).flatMap((series) =>
  Object.entries(series.books).map(([slug, book], index) => ({
    slug,
    label: `${series.title} ${ROMAN[index]}`,
    series,
    book,
  })),
);

export function getBook(slug: string): BookEntry | undefined {
  return BOOKS.find((entry) => entry.slug === slug);
}

export function bookParts(book: Book): PartEntry[] {
  return Object.entries(book.parts).map(([key, part], index) => ({ key, number: index + 1, part }));
}

export function partChapters(part: PartEntry): ChapterEntry[] {
  return Object.entries(part.part.chapters).map(([name, chapter], index) => ({
    name,
    number: `${part.number}.${index + 1}`,
    part,
    chapter,
  }));
}

export function bookChapters(book: Book): ChapterEntry[] {
  return bookParts(book).flatMap(partChapters);
}

export function getPart(slug: string, key: string): PartEntry | undefined {
  const entry = getBook(slug);
  return entry ? bookParts(entry.book).find((part) => part.key === key) : undefined;
}

export function getChapter(slug: string, name: string): ChapterEntry | undefined {
  const entry = getBook(slug);
  return entry ? bookChapters(entry.book).find((chapter) => chapter.name === name) : undefined;
}

export function isAuthored(chapter: Chapter): boolean {
  return (chapter.body?.length ?? 0) > 0;
}

export function nextAuthoredChapter(slug: string, name: string): ChapterEntry | undefined {
  const entry = getBook(slug);
  if (!entry) return undefined;
  const chapters = bookChapters(entry.book);
  const index = chapters.findIndex((chapter) => chapter.name === name);
  return index < 0 ? undefined : chapters.slice(index + 1).find((next) => isAuthored(next.chapter));
}

export function chapterFromPath(pathname: string): { book: BookEntry; chapter: ChapterEntry } | undefined {
  const match = /^\/books\/([^/]+)\/chapters\/([^/]+)$/.exec(pathname);
  if (!match) return undefined;
  try {
    const book = getBook(decodeURIComponent(match[1]));
    const chapter = book && getChapter(book.slug, decodeURIComponent(match[2]));
    return book && chapter ? { book, chapter } : undefined;
  } catch {
    return undefined;
  }
}

export function instrumentFromPath(pathname: string): InstrumentSlug | undefined {
  const match = /^\/instruments\/([^/]+)$/.exec(pathname);
  if (!match) return undefined;
  try {
    const slug = decodeURIComponent(match[1]);
    return isInstrumentSlug(slug) ? slug : undefined;
  } catch {
    return undefined;
  }
}

function isInstrumentSlug(value: string): value is InstrumentSlug {
  return Object.hasOwn(INSTRUMENTS, value);
}

/**
 * The book and pinned figure named by `?book=<slug>&figure=<chapter>`. `book` is
 * kept whenever it names a real book; `chapter` only when it has a pinned figure.
 * `defaultBook` stands in for pages whose path already names the book.
 */
export function resolveFigureRef(
  search: string,
  defaultBook?: string,
): { book?: BookEntry; chapter?: ChapterEntry } {
  const params = new URLSearchParams(search);
  const slug = params.get('book') ?? defaultBook;
  const name = params.get('figure');
  const book = slug ? getBook(slug) : undefined;
  const chapter = book && name ? getChapter(book.slug, name) : undefined;
  return chapter?.chapter.figure ? { book, chapter } : book ? { book } : {};
}

export function figureToTilingState(figure: Figure): TilingState {
  const state = structuredClone(INITIAL_STATE);
  state.currentTiling = figure.tiling;
  state.patternParams = { ...state.patternParams, ...figure.patternParams };
  if (figure.rotation !== undefined) state.rotation = figure.rotation;
  if (figure.colorScheme !== undefined) state.colorScheme = figure.colorScheme;
  if (figure.zoomLevel !== undefined) state.zoomLevel = figure.zoomLevel;
  return state;
}

export function classificationCodes(msc: MscClassification): readonly MscCode[] {
  return Array.from(new Set<MscCode>([msc.primary, ...(msc.secondary ?? [])]));
}

export function getActiveMscCodes(): readonly MscCode[] {
  return Array.from(new Set(BOOKS.flatMap(({ book }) => classificationCodes(book.msc))));
}

export function getBooksByMsc(code: MscCode): readonly BookEntry[] {
  return BOOKS.filter(({ book }) => classificationCodes(book.msc).includes(code));
}

export function getRelatedActiveMscCodes(code: MscCode): readonly MscCode[] {
  const active = new Set(getActiveMscCodes());
  return getRelatedMscCodes(code).filter((related) => related !== code && active.has(related));
}

export interface MscAreaEntry {
  area: MscAreaCode;
  label: string;
  /** Books carrying any code in this area. */
  bookCount: number;
  codes: { code: MscCode; bookCount: number }[];
}

/** Areas and codes with published books, in code order. Nothing unused is listed. */
export function getActiveMscAreas(): MscAreaEntry[] {
  const active = [...getActiveMscCodes()].sort();
  return (Object.keys(MSC_AREAS) as MscAreaCode[])
    .sort()
    .map((area) => {
      const codes = active
        .filter((code) => getMscSubject(code).area === area)
        .map((code) => ({ code, bookCount: getBooksByMsc(code).length }));
      const books = new Set(codes.flatMap(({ code }) => getBooksByMsc(code).map(({ slug }) => slug)));
      return { area, label: mscAreaLabel(area), bookCount: books.size, codes };
    })
    .filter(({ codes }) => codes.length > 0);
}

/** Case-insensitive match on code, short label, official text and area name. */
export function searchActiveMsc(query: string): MscAreaEntry[] {
  const needle = query.trim().toLowerCase();
  const areas = getActiveMscAreas();
  if (!needle) return areas;
  const contains = (text: string) => text.toLowerCase().includes(needle);
  return areas.flatMap((entry) => {
    if (contains(entry.area) || contains(entry.label)) return [entry];
    const codes = entry.codes.filter(({ code }) => {
      const subject = getMscSubject(code);
      return contains(code) || contains(subject.shortLabel) || contains(formatMscText(subject.officialText));
    });
    return codes.length > 0 ? [{ ...entry, codes }] : [];
  });
}

/** `?msc=<code|area>`, accepted only when it names something with published books. */
export function parseMscSelection(search: string): MscSelection | null {
  const value = new URLSearchParams(search).get('msc');
  if (!value) return null;
  if (isMscCode(value)) return getActiveMscCodes().includes(value) ? value : null;
  if (isMscArea(value)) return getActiveMscAreas().some(({ area }) => area === value) ? value : null;
  return null;
}

export function booksBySelection(selection: MscSelection | null): readonly BookEntry[] {
  if (!selection) return BOOKS;
  if (isMscArea(selection)) {
    return BOOKS.filter(({ book }) =>
      classificationCodes(book.msc).some((code) => getMscSubject(code).area === selection));
  }
  return getBooksByMsc(selection);
}

/** Books whose title, number, series or subject contains every word of the query. */
export function searchBooks(query: string): readonly BookEntry[] {
  const words = query.toLowerCase().split(/\s+/).filter(Boolean);
  if (words.length === 0) return BOOKS;
  return BOOKS.filter(({ label, series, book }) => {
    const subjects = classificationCodes(book.msc).map((code) => {
      const subject = getMscSubject(code);
      return `${code} ${subject.shortLabel}`;
    });
    const haystack = [book.title, label, series.title, ...subjects].join(' ').toLowerCase();
    return words.every((word) => haystack.includes(word));
  });
}
