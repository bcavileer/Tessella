import { useState } from 'react';
import { Link } from 'wouter';
import { ChapterFigure } from '@/components/book/chapter-figure';
import { PageTitleBar, PublicationHeader } from '@/components/shell/publication-header';
import {
  book1,
  chapterHref,
  figureToTilingState,
  getChapter,
  partHref,
} from '@/lib/book/book-1';
import { BOOK_PATHS } from '@/lib/book/books';
import { readPermalink } from '@/lib/permalink';
import type { TilingState } from '@/types/tiling';
import NotFound from '@/pages/not-found';

export default function BookChapterPage({ chapterId }: { chapterId: string }) {
  const chapter = getChapter(chapterId);
  const [tilingState, setTilingState] = useState<TilingState>(() =>
    new URLSearchParams(window.location.search).has('tiling')
      ? readPermalink(window.location.search).state
      : chapter?.figure
        ? figureToTilingState(chapter.figure)
        : readPermalink(window.location.search).state,
  );
  if (!chapter) return <NotFound />;
  const part = book1.parts.find((candidate) =>
    candidate.chapters.some(({ id }) => id === chapterId),
  );
  const chapterPosition = book1.parts.flatMap((bookPart) =>
    bookPart.chapters.map((item) => ({ chapter: item, part: bookPart })),
  );
  const currentIndex = chapterPosition.findIndex(({ chapter: item }) => item.id === chapterId);
  const previous = chapterPosition[currentIndex - 1];
  const next = chapterPosition[currentIndex + 1];

  return (
    <div className="min-h-screen bg-background text-foreground">
      <PublicationHeader
        book={1}
        lens="Chapters"
        state={tilingState}
        figureId={chapter.figure ? chapter.id : undefined}
      />
      <PageTitleBar title={`${chapter.id} ${chapter.title}`} subtitle={part?.title} />
      <main className="mx-auto max-w-5xl px-5 py-8 sm:px-8">
        <nav aria-label="Book location" className="mb-6 text-sm">
          <Link
            href={BOOK_PATHS.book1.home}
            className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          >
            Book I
          </Link>
          {part && (
            <>
              <span className="mx-2 text-muted-foreground">/</span>
              <Link
                href={partHref(part.number)}
                className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
              >
                Part {part.number}: {part.title}
              </Link>
            </>
          )}
        </nav>
        <article className="space-y-6">
          {chapter.idea && (
            <p className="max-w-prose font-display text-xl leading-relaxed">{chapter.idea}</p>
          )}
          {chapter.fieldNote && (
            <aside className="max-w-prose border-l-2 border-primary/50 pl-4 text-sm text-muted-foreground">
              {chapter.fieldNote}
            </aside>
          )}
          {chapter.figure && (
            <ChapterFigure
              chapterId={chapter.id}
              title={chapter.title}
              figure={chapter.figure}
              tilingState={tilingState}
              onTilingStateChange={setTilingState}
            />
          )}
        </article>
        <nav aria-label="Chapter navigation" className="mt-8 flex justify-between gap-4 border-t border-border pt-4 text-sm">
          {previous ? (
            <Link
              href={chapterHref(previous.chapter.id)}
              className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
            >
              Previous: {previous.chapter.id} {previous.chapter.title}
            </Link>
          ) : <span />}
          {next && (
            <Link
              href={chapterHref(next.chapter.id)}
              className="ml-auto text-right text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
            >
              Next: {next.chapter.id} {next.chapter.title}
            </Link>
          )}
        </nav>
      </main>
    </div>
  );
}
