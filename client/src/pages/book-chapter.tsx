import { useState } from 'react';
import { Link } from 'wouter';
import { ChapterFigure } from '@/components/book/chapter-figure';
import { SquareGridSymmetry } from '@/components/book/interactives/square-grid-symmetry';
import { PageTitleBar, PublicationHeader } from '@/components/shell/publication-header';
import {
  book1,
  chapterHref,
  figureToTilingState,
  getChapter,
  lensHref,
  nextAuthoredChapter,
  partHref,
} from '@/lib/book/book-1';
import { BOOK_PATHS } from '@/lib/book/books';
import { CHAPTER_PROOF_ANCHOR, leanSourceHref } from '@/lib/lean-source';
import { readPermalink } from '@/lib/permalink';
import type { TilingState } from '@/types/tiling';
import NotFound from '@/pages/not-found';

export default function BookChapterPage({ chapterId }: { chapterId: string }) {
  const chapter = getChapter(chapterId);
  const [initialState] = useState<TilingState>(() =>
    new URLSearchParams(window.location.search).has('tiling')
      ? readPermalink(window.location.search).state
      : chapter?.figure
        ? figureToTilingState(chapter.figure)
        : readPermalink(window.location.search).state,
  );
  const [tilingState, setTilingState] = useState(initialState);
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
  const chapterPath = chapterHref(chapter.id);
  const figureHref = chapter.figure && chapterHref(chapter.id, tilingState, chapter.id);
  const returnHref = figureHref && figureHref !== chapterHref(chapter.id, initialState, chapter.id)
    ? figureHref
    : `${chapterPath}${window.location.search}`;
  const [leadParagraph, ...remainingParagraphs] = chapter.body ?? [];
  const upcomingNext = chapter.upcomingNote ? nextAuthoredChapter(chapter.id) : undefined;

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
          {chapter.upcomingNote && (
            <section
              aria-labelledby="upcoming-status"
              className="max-w-prose space-y-3 rounded-md border border-border bg-muted/40 px-4 py-3 text-sm"
            >
              <h2 id="upcoming-status" className="font-mono text-xs uppercase tracking-[0.14em] text-muted-foreground">
                Upcoming chapter
              </h2>
              <p role="note" className="text-muted-foreground">{chapter.upcomingNote}</p>
              {upcomingNext ? (
                <p>
                  <Link
                    href={chapterHref(upcomingNext.id)}
                    className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
                  >
                    Continue reading: {upcomingNext.id} {upcomingNext.title}
                  </Link>
                </p>
              ) : part && (
                <p>
                  <Link
                    href={partHref(part.number)}
                    className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
                  >
                    Back to Part {part.number}: {part.title}
                  </Link>
                </p>
              )}
            </section>
          )}
          {leadParagraph && (
            <p className="max-w-prose leading-relaxed">{leadParagraph}</p>
          )}
          {chapter.instrument?.kind === 'square-grid-symmetry' ? (
            <SquareGridSymmetry caption={chapter.instrument.caption} />
          ) : chapter.figure && (
            <ChapterFigure
              chapterId={chapter.id}
              title={chapter.title}
              figure={chapter.figure}
              tilingState={tilingState}
              onTilingStateChange={setTilingState}
            />
          )}
          {remainingParagraphs.length > 0 && (
            <div className="max-w-prose space-y-4 leading-relaxed">
              {remainingParagraphs.map((paragraph) => <p key={paragraph}>{paragraph}</p>)}
            </div>
          )}
          {chapter.fieldNote && (
            <aside aria-label="Field note" className="max-w-prose border-l-2 border-primary/50 pl-4 text-sm text-muted-foreground">
              {chapter.fieldNote}
            </aside>
          )}
          {chapter.proofBoundary && (
            <section aria-labelledby={CHAPTER_PROOF_ANCHOR} className="max-w-prose space-y-3 rounded-lg border border-border bg-card p-4 text-sm">
              <h2 id={CHAPTER_PROOF_ANCHOR} className="scroll-mt-32 font-display text-lg">Proof boundary</h2>
              <details className="rounded-md bg-muted/40 px-3 py-2">
                <summary className="cursor-pointer font-medium focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring">
                  How to read this
                </summary>
                <dl className="mt-2 space-y-2 text-muted-foreground">
                  <div>
                    <dt className="font-medium text-foreground">Exact model</dt>
                    <dd>A theorem about the ideal mathematical tiling, with exact numbers, checked by Lean.</dd>
                  </div>
                  <div>
                    <dt className="font-medium text-foreground">Runtime correspondence</dt>
                    <dd>A proof about the tile data returned under stated conditions. It does not by itself prove that the rendered frame is a complete tiling.</dd>
                  </div>
                  <div>
                    <dt className="font-medium text-foreground">Viewport verified</dt>
                    <dd>A proof that the visible frame is covered exactly once, with no gaps or overlaps.</dd>
                  </div>
                </dl>
              </details>
              <div>
                <h3 className="font-medium">Proved</h3>
                <p className="text-muted-foreground">{chapter.proofBoundary.proved}</p>
              </div>
              <div>
                <h3 className="font-medium">Open</h3>
                <p className="text-muted-foreground">{chapter.proofBoundary.open}</p>
              </div>
              <ul aria-label="Lean sources" className="flex flex-wrap gap-x-4 gap-y-2">
                {chapter.proofBoundary.leanLinks?.map((leanLink) => (
                  <li key={`${leanLink.path}#${leanLink.theorem ?? ''}`}>
                    <Link
                      href={leanSourceHref(leanLink.path, leanLink.theorem, `${returnHref}#${CHAPTER_PROOF_ANCHOR}`)}
                      className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
                    >
                      {leanLink.label}
                    </Link>
                  </li>
                ))}
                <li>
                  <Link
                    href={chapter.figure
                      ? lensHref(BOOK_PATHS.book1.proof, tilingState, chapter.id)
                      : BOOK_PATHS.book1.proof}
                    className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
                  >
                    {chapter.figure ? 'Proof Scope' : 'General Proof Scope'}
                  </Link>
                </li>
              </ul>
            </section>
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
