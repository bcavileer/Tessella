import { getChapter } from './book/book-1';
import { BOOK_PATHS } from './book/books';
import sourceManifest from './lean-source-modules.json';

export interface LeanSourceSegment {
  text: string;
  className: string | null;
}

export interface LeanSourceDeclaration {
  name: string;
  startLine: number;
  endLine: number;
}

export interface LeanSourceDocument {
  schemaVersion: 1;
  module: string;
  path: string;
  segments: LeanSourceSegment[];
  declarations: LeanSourceDeclaration[];
}

export const LEAN_SOURCE_MODULES = sourceManifest.modules;
export const CHAPTER_PROOF_ANCHOR = 'proof-boundary';
export const PROOF_SCOPE_ANCHOR = 'proof-evidence';

const TOKEN_CLASSES = new Set([
  'keyword',
  'delimiter',
  'constant',
  'variable',
  'wildcard',
  'string',
  'number',
  'option',
  'comment',
  'type',
  'module',
  'typed',
  'operator',
  'bracket',
  'separator',
  'unknown',
]);

function asRecord(value: unknown): Record<string, unknown> | undefined {
  return value !== null && typeof value === 'object' && !Array.isArray(value)
    ? value as Record<string, unknown>
    : undefined;
}

function isLeanSourceSegment(value: unknown): value is LeanSourceSegment {
  const segment = asRecord(value);
  return segment !== undefined
    && typeof segment.text === 'string'
    && (segment.className === null
      || (typeof segment.className === 'string' && TOKEN_CLASSES.has(segment.className)));
}

function isLeanSourceDeclaration(value: unknown): value is LeanSourceDeclaration {
  const declaration = asRecord(value);
  return declaration !== undefined
    && typeof declaration.name === 'string'
    && typeof declaration.startLine === 'number'
    && Number.isSafeInteger(declaration.startLine)
    && declaration.startLine > 0
    && typeof declaration.endLine === 'number'
    && Number.isSafeInteger(declaration.endLine)
    && declaration.endLine >= declaration.startLine;
}

function isLeanSourceDocument(value: unknown, module: string): value is LeanSourceDocument {
  const document = asRecord(value);
  if (!document) return false;
  return document.schemaVersion === 1
    && document.module === module
    && typeof document.path === 'string'
    && Array.isArray(document.segments)
    && document.segments.every(isLeanSourceSegment)
    && Array.isArray(document.declarations)
    && document.declarations.every(isLeanSourceDeclaration);
}

export function leanSourceHref(path: string, theorem?: string, returnTo?: string): string {
  const source = LEAN_SOURCE_MODULES.find((module) => module.path === path);
  if (!source) throw new Error(`Lean source module is not in the published source manifest: ${path}`);
  const query = new URLSearchParams();
  if (theorem) query.set('theorem', theorem);
  if (returnTo) query.set('returnTo', returnTo);
  const suffix = query.size > 0 ? `?${query}` : '';
  return `/source/${encodeURIComponent(source.name)}${suffix}`;
}

const PROOF_SCOPE_RETURN = BOOK_PATHS.book1.proof;
const CHAPTER_RETURN_PREFIX = `${BOOK_PATHS.book1.chapter}/`;

function isChapterReturnPath(pathname: string): boolean {
  if (!pathname.startsWith(CHAPTER_RETURN_PREFIX)) return false;
  const segment = pathname.slice(CHAPTER_RETURN_PREFIX.length);
  if (segment.includes('/')) return false;
  try {
    return getChapter(decodeURIComponent(segment)) !== undefined;
  } catch {
    return false;
  }
}

export function leanSourceReturnHref(returnTo: string | null): string {
  if (!returnTo) return PROOF_SCOPE_RETURN;
  try {
    const url = new URL(returnTo, 'https://tessella.invalid');
    if (
      url.origin !== 'https://tessella.invalid'
      || (url.pathname !== PROOF_SCOPE_RETURN && !isChapterReturnPath(url.pathname))
    ) {
      return PROOF_SCOPE_RETURN;
    }
    return `${url.pathname}${url.search}${url.hash}`;
  } catch {
    return PROOF_SCOPE_RETURN;
  }
}

export function leanSourceReturnLabel(href: string): string {
  return href.startsWith(CHAPTER_RETURN_PREFIX) ? 'Back to chapter' : 'Back to Proof Scope';
}

export async function loadLeanSource(module: string): Promise<LeanSourceDocument> {
  if (!LEAN_SOURCE_MODULES.some((entry) => entry.name === module)) {
    throw new Error(`Lean source module is not published: ${module}`);
  }
  const response = await fetch(`${import.meta.env.BASE_URL}lean-source/${encodeURIComponent(module)}.json`);
  if (!response.ok) throw new Error(`Could not load Lean source (${response.status} ${response.statusText}).`);
  const value: unknown = await response.json();
  if (!isLeanSourceDocument(value, module)) throw new Error('The generated Lean source data has an invalid format.');
  return value;
}

export function splitLeanSourceLines(segments: readonly LeanSourceSegment[]): LeanSourceSegment[][] {
  const lines: LeanSourceSegment[][] = [[]];
  for (const segment of segments) {
    const parts = segment.text.split('\n');
    parts.forEach((text, index) => {
      if (text) lines[lines.length - 1].push({ ...segment, text });
      if (index < parts.length - 1) lines.push([]);
    });
  }
  const endsWithNewline = segments.at(-1)?.text.endsWith('\n') ?? false;
  if (endsWithNewline && lines.length > 1 && lines.at(-1)?.length === 0) lines.pop();
  return lines;
}
