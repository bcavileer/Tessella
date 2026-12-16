import { Link } from 'wouter';
import { PageTitleBar, PublicationHeader } from '@/components/shell/publication-header';
import { book1, chapterHref, figureToTilingState, getChapter, partHref } from '@/lib/book/book-1';
import { BOOK_PATHS } from '@/lib/book/books';
import { readPermalink } from '@/lib/permalink';
import type { TilingState } from '@/types/tiling';

export default function BookHome() {
  const search = window.location.search;
  const state: TilingState = readPermalink(search).state;
  const requestedFigureId = new URLSearchParams(search).get('figure') ?? undefined;
  const requestedChapter = requestedFigureId ? getChapter(requestedFigureId) : undefined;
  const figureId = requestedChapter?.figure ? requestedChapter.id : undefined;

  return (
    <div className="min-h-screen bg-background text-foreground">
      <PublicationHeader book={1} lens="Chapters" state={state} figureId={figureId} />
      <PageTitleBar title={book1.title} subtitle={book1.description} />
      <main className="mx-auto max-w-6xl px-5 py-8 sm:px-8">
        <section aria-labelledby="book-contents">
          <h2 id="book-contents" className="mb-6 font-display text-3xl">Contents</h2>
          <div className="grid gap-5 md:grid-cols-2">
            {book1.parts.map((part) => (
              <article key={part.number} className="rounded-lg border border-border bg-card p-5 shadow-sm">
                <Link
                  href={partHref(part.number)}
                  className="font-mono text-xs uppercase tracking-[0.14em] text-muted-foreground hover:text-primary focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
                >
                  Part {part.number}
                </Link>
                <h3 className="mt-1 font-display text-2xl">
                  <Link href={partHref(part.number)}>{part.title}</Link>
                </h3>
                <ol className="mt-4 divide-y divide-border">
                  {part.chapters.map((chapter) => {
                    const stateForFigure = chapter.figure ? figureToTilingState(chapter.figure) : null;
                    const href = chapterHref(
                      chapter.id,
                      stateForFigure ?? undefined,
                      stateForFigure ? chapter.id : undefined,
                    );

                    return (
                      <li key={chapter.id} className="py-2">
                        <Link
                          href={href}
                          className="flex min-h-10 items-center gap-3 rounded-sm text-sm hover:text-primary focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
                        >
                          <span className="font-mono text-xs text-muted-foreground">{chapter.id}</span>
                          <span>{chapter.title}</span>
                          {chapter.upcomingNote ? (
                            <span className="ml-auto shrink-0 whitespace-nowrap text-xs text-muted-foreground">Upcoming</span>
                          ) : (chapter.figure || chapter.instrument) && (
                            <span className="ml-auto shrink-0 whitespace-nowrap text-xs text-primary">Interactive figure</span>
                          )}
                        </Link>
                      </li>
                    );
                  })}
                </ol>
              </article>
            ))}
          </div>
        </section>
      </main>
    </div>
  );
}
