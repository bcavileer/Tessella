import { isReferenceId, type ReferenceId } from './references.ts';

export interface TextToken {
  kind: 'text';
  value: string;
}

export interface MathToken {
  kind: 'math';
  tex: string;
}

export interface CitationToken {
  kind: 'cite';
  id: ReferenceId;
}

export interface ChapterLinkToken {
  kind: 'chapter';
  book: string;
  chapter: string;
  label?: string;
}

export type ProseToken = TextToken | MathToken | CitationToken | ChapterLinkToken;

const REFERENCE_ID = /^[A-Z][A-Z0-9_]*$/;
const SLUG = /^[a-z0-9]+(?:-[a-z0-9]+)*$/;

export function parseProse(text: string): ProseToken[] {
  const tokens: ProseToken[] = [];
  let plain = '';
  let index = 0;

  const flushPlain = () => {
    if (!plain) return;
    tokens.push({ kind: 'text', value: plain });
    plain = '';
  };

  while (index < text.length) {
    const character = text[index];
    if (character === '\\' && text[index + 1] === '$') {
      plain += '$';
      index += 2;
      continue;
    }

    if (character === '$') {
      flushPlain();
      const start = index + 1;
      let end = start;
      while (end < text.length) {
        if (text[end] === '\\') {
          end += 2;
          continue;
        }
        if (text[end] === '$') break;
        end += 1;
      }
      if (end === text.length) throw new SyntaxError('Unclosed inline math delimiter "$".');
      const tex = text.slice(start, end).trim();
      if (!tex) throw new SyntaxError('Inline math must not be empty.');
      tokens.push({ kind: 'math', tex });
      index = end + 1;
      continue;
    }

    if (text.startsWith('[@', index)) {
      flushPlain();
      const end = text.indexOf(']', index + 2);
      if (end < 0) throw new SyntaxError('Unclosed citation token; expected [@REFERENCE_ID].');
      const id = text.slice(index + 2, end);
      if (!REFERENCE_ID.test(id)) throw new SyntaxError(`Malformed citation id "${id}".`);
      if (!isReferenceId(id)) throw new SyntaxError(`Unknown citation id "${id}".`);
      tokens.push({ kind: 'cite', id });
      index = end + 1;
      continue;
    }

    if (text.startsWith('[[', index)) {
      flushPlain();
      const end = text.indexOf(']]', index + 2);
      if (end < 0) throw new SyntaxError('Unclosed chapter link; expected [[book/chapter]].');
      const target = text.slice(index + 2, end);
      const [path, label, ...extra] = target.split('|');
      const [book, chapter, ...pathExtra] = path.split('/');
      if (
        extra.length > 0
        || pathExtra.length > 0
        || !book
        || !chapter
        || !SLUG.test(book)
        || !SLUG.test(chapter)
        || (label !== undefined && !label.trim())
      ) {
        throw new SyntaxError(`Malformed chapter link "${target}"; expected [[book/chapter]] or [[book/chapter|label]].`);
      }
      tokens.push({ kind: 'chapter', book, chapter, ...(label ? { label: label.trim() } : {}) });
      index = end + 2;
      continue;
    }

    if (text.startsWith(']]', index)) throw new SyntaxError('Unexpected chapter-link terminator "]]".');
    plain += character;
    index += 1;
  }

  flushPlain();
  return tokens;
}

export function prosePlainText(text: string): string {
  return parseProse(text).map((token) => {
    if (token.kind === 'text') return token.value;
    if (token.kind === 'math') return token.tex;
    if (token.kind === 'chapter') return token.label ?? ' ';
    return ' ';
  }).join('');
}
