import { Link } from 'wouter';
import { getChapter } from '@/catalog/lookup';
import { chapterHref } from '@/catalog/routes';
import { referenceId } from '@/content/references';
import { parseProse } from '@/content/prose-syntax';
import type { ChapterSource } from '@/content/types';
import { COMPILED_MATH } from 'virtual:tessella-katex';

export function ChapterProse({ text, sources = [] }: { text: string; sources?: readonly ChapterSource[] }) {
  return <>{parseProse(text).map((token, index) => {
    const key = `${token.kind}-${index}`;
    if (token.kind === 'text') return <span key={key}>{token.value}</span>;
    if (token.kind === 'math') {
      const html = COMPILED_MATH[token.tex];
      if (!html) throw new Error(`Inline math was not compiled for "${token.tex}".`);
      return <span key={key} className="katex-inline" dangerouslySetInnerHTML={{ __html: html }} />;
    }
    if (token.kind === 'cite') {
      const sourceIndex = sources.findIndex((source) => referenceId(source) === token.id);
      if (sourceIndex < 0) throw new Error(`Citation [@${token.id}] is not listed in this chapter's sources.`);
      return (
        <a
          key={key}
          href={`#source-${token.id}`}
          aria-label={`Source ${sourceIndex + 1}`}
          className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
        >
          [{sourceIndex + 1}]
        </a>
      );
    }
    const target = getChapter(token.book, token.chapter);
    if (!target) throw new Error(`Chapter link [[${token.book}/${token.chapter}]] does not resolve.`);
    return (
      <Link
        key={key}
        href={chapterHref(token.book, token.chapter)}
        className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
      >
        {token.label ?? target.chapter.title}
      </Link>
    );
  })}</>;
}
