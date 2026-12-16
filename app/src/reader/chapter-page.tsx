import { lazy, Suspense, useState } from 'react';
import { Link } from 'wouter';
import { PageTitleBar, PublicationHeader } from '@/site/header';
import NotFound from '@/site/not-found';
import { bookChapters, figureToTilingState, getBook, getChapter, nextAuthoredChapter } from '@/catalog/lookup';
import { SHARED_PATHS, bookHref, chapterHref, partHref } from '@/catalog/routes';
import { ChapterProse } from './chapter-prose';
import { CHAPTER_PROOF_ANCHOR, leanSourceHref } from '@/proof/lean-source';
import { readPermalink } from '@/tilings/scene/permalink';
import type { TilingState } from '@/tilings/scene/state';

const ChapterFigure = lazy(() =>
  import('./chapter-figure').then((module) => ({ default: module.ChapterFigure })),
);

export default function ChapterPage({ bookSlug, chapterName }: { bookSlug: string; chapterName: string }) {
  const book = getBook(bookSlug);
  const entry = book && getChapter(book.slug, chapterName);
  const [initialState] = useState<TilingState>(() =>
    new URLSearchParams(window.location.search).has('tiling')
      ? readPermalink(window.location.search).state
      : entry?.chapter.figure
        ? figureToTilingState(entry.chapter.figure)
        : readPermalink(window.location.search).state,
  );
  const [tilingState, setTilingState] = useState(initialState);
  if (!book || !entry) return <NotFound />;
  const { chapter, part } = entry;
  const chapters = bookChapters(book.book);
  const currentIndex = chapters.findIndex((item) => item.name === chapterName);
  const previous = chapters[currentIndex - 1];
  const next = chapters[currentIndex + 1];
  const chapterPath = chapterHref(book.slug, chapterName);
  const figureHref = chapter.figure && chapterHref(book.slug, chapterName, tilingState, chapterName);
  const returnHref = figureHref && figureHref !== chapterHref(book.slug, chapterName, initialState, chapterName)
    ? figureHref
    : `${chapterPath}${window.location.search}`;
  const [leadParagraph, ...remainingParagraphs] = chapter.body ?? [];
  const upcomingNext = chapter.upcomingNote ? nextAuthoredChapter(book.slug, chapterName) : undefined;

  return (
    <div className="min-h-screen bg-background text-foreground">
      <PublicationHeader book={book.slug} />
      <PageTitleBar title={`${entry.number} ${chapter.title}`} subtitle={part.part.title} />
      <main className="mx-auto max-w-5xl px-5 py-8 sm:px-8">
        <nav aria-label="Book location" className="mb-6 text-sm">
          <Link
            href={bookHref(book.slug)}
            className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          >
            {book.label}: {book.book.title}
          </Link>
          <span className="mx-2 text-muted-foreground">/</span>
          <Link
            href={partHref(book.slug, part.key)}
            className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          >
            Part {part.number}: {part.part.title}
          </Link>
        </nav>
        <article className="space-y-6">
          {chapter.idea && (
            <p className="max-w-prose font-display text-xl leading-relaxed">
              <ChapterProse text={chapter.idea} sources={chapter.sources} />
            </p>
          )}
          {chapter.upcomingNote && (
            <section
              aria-labelledby="upcoming-status"
              className="max-w-prose space-y-3 rounded-md border border-border bg-muted/40 px-4 py-3 text-sm"
            >
              <h2 id="upcoming-status" className="font-mono text-xs uppercase tracking-[0.14em] text-muted-foreground">
                Upcoming chapter
              </h2>
              <p role="note" className="text-muted-foreground">
                <ChapterProse text={chapter.upcomingNote} sources={chapter.sources} />
              </p>
              {upcomingNext ? (
                <p>
                  <Link
                    href={chapterHref(book.slug, upcomingNext.name)}
                    className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
                  >
                    Continue reading: {upcomingNext.number} {upcomingNext.chapter.title}
                  </Link>
                </p>
              ) : (
                <p>
                  <Link
                    href={partHref(book.slug, part.key)}
                    className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
                  >
                    Back to Part {part.number}: {part.part.title}
                  </Link>
                </p>
              )}
            </section>
          )}
          {leadParagraph && (
            <p className="max-w-prose leading-relaxed">
              <ChapterProse text={leadParagraph} sources={chapter.sources} />
            </p>
          )}
          {chapter.instrument ? (
            <chapter.instrument.Component caption={chapter.instrument.caption} />
          ) : chapter.figure && (
            <Suspense fallback={<p role="status" className="max-w-prose text-sm text-muted-foreground">Loading figure...</p>}>
              <ChapterFigure
                bookSlug={book.slug}
                chapterName={chapterName}
                number={entry.number}
                title={chapter.title}
                figure={chapter.figure}
                tilingState={tilingState}
                onTilingStateChange={setTilingState}
              />
            </Suspense>
          )}
          {remainingParagraphs.length > 0 && (
            <div className="max-w-prose space-y-4 leading-relaxed">
              {remainingParagraphs.map((paragraph) => (
                <p key={paragraph}><ChapterProse text={paragraph} sources={chapter.sources} /></p>
              ))}
            </div>
          )}
          {chapter.fieldNote && (
            <aside aria-label="Field note" className="max-w-prose border-l-2 border-primary/50 pl-4 text-sm text-muted-foreground">
              <ChapterProse text={chapter.fieldNote} sources={chapter.sources} />
            </aside>
          )}
          {chapter.sources && chapter.sources.length > 0 && (
            <section aria-labelledby="chapter-sources" className="max-w-prose space-y-2 border-t border-border pt-4">
              <h2 id="chapter-sources" className="font-mono text-xs uppercase tracking-[0.14em] text-muted-foreground">
                Sources
              </h2>
              <ul className="space-y-1.5 text-sm">
                {chapter.sources.map(({ citation, id, url }, index) => (
                  <li key={id} id={`source-${id}`}>
                    <a
                      href={url}
                      target="_blank"
                      rel="noopener noreferrer"
                      className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
                    >
                      [{index + 1}] {citation}
                    </a>
                  </li>
                ))}
              </ul>
            </section>
          )}
          {chapter.proofBoundary && (
            <section aria-labelledby={CHAPTER_PROOF_ANCHOR} className="max-w-prose space-y-3 rounded-lg border border-border bg-card p-4 text-sm">
              <h2 id={CHAPTER_PROOF_ANCHOR} className="scroll-mt-32 font-display text-lg">Proof boundary</h2>
              <details className="text-xs">
                <summary className="w-fit cursor-pointer font-mono text-muted-foreground hover:text-foreground focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring">
                  Terms
                </summary>
                <dl className="mt-2 space-y-1.5 rounded-md border border-border bg-muted/40 p-2.5 text-sm text-muted-foreground">
                  <div>
                    <dt className="font-medium text-foreground">Exact model</dt>
                    <dd>Theorem about the exact mathematical definition, without floating point.</dd>
                  </div>
                  <div>
                    <dt className="font-medium text-foreground">Runtime correspondence</dt>
                    <dd>Theorem about the output returned by the compiled generator under stated bounds.</dd>
                  </div>
                </dl>
              </details>
              <dl className="space-y-2.5">
                <div>
                  <dt className="font-medium">Proved</dt>
                  <dd className="text-muted-foreground">
                    <ChapterProse text={chapter.proofBoundary.proved} sources={chapter.sources} />
                  </dd>
                </div>
                <div>
                  <dt className="font-medium">Open</dt>
                  <dd className="text-muted-foreground">
                    <ChapterProse text={chapter.proofBoundary.open} sources={chapter.sources} />
                  </dd>
                </div>
              </dl>
              <ul aria-label="Lean sources" className="flex flex-wrap gap-x-4 gap-y-2 border-t border-border pt-3">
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
                    href={SHARED_PATHS.proof}
                    className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
                  >
                    All proofs
                  </Link>
                </li>
              </ul>
            </section>
          )}
        </article>
        <nav aria-label="Chapter navigation" className="mt-8 flex justify-between gap-4 border-t border-border pt-4 text-sm">
          {previous ? (
            <Link
              href={chapterHref(book.slug, previous.name)}
              className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
            >
              Previous: {previous.number} {previous.chapter.title}
            </Link>
          ) : <span />}
          {next && (
            <Link
              href={chapterHref(book.slug, next.name)}
              className="ml-auto text-right text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
            >
              Next: {next.number} {next.chapter.title}
            </Link>
          )}
        </nav>
      </main>
    </div>
  );
}
