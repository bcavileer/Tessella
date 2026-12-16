import { Link } from 'wouter';
import { PageTitleBar, PublicationHeader } from '@/components/shell/publication-header';
import { chapterHref, figureToTilingState, getPart } from '@/lib/book/book-1';
import { BOOK_PATHS } from '@/lib/book/books';
import { readPermalink } from '@/lib/permalink';
import NotFound from '@/pages/not-found';

export default function BookPartPage({ partId }: { partId: string }) {
  const part = getPart(Number(partId));
  if (!part || String(part.number) !== partId) return <NotFound />;
  const state = readPermalink(window.location.search).state;

  return (
    <div className="min-h-screen bg-background text-foreground">
      <PublicationHeader book={1} lens="Chapters" state={state} />
      <PageTitleBar
        title={`Part ${part.number}: ${part.title}`}
        subtitle={part.intro}
      />
      <main className="mx-auto max-w-4xl px-5 py-8 sm:px-8">
        <nav aria-label="Book location" className="mb-6 text-sm">
          <Link
            href={BOOK_PATHS.book1.home}
            className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          >
            Book I
          </Link>
        </nav>
        <section aria-labelledby="part-chapters">
          <h2 id="part-chapters" className="mb-4 font-display text-2xl">Chapters</h2>
          <ol className="divide-y divide-border rounded-lg border border-border bg-card px-4">
            {part.chapters.map((chapter) => {
              const figureState = chapter.figure
                ? figureToTilingState(chapter.figure)
                : undefined;
              return (
                <li key={chapter.id} className="py-2">
                  <Link
                    href={chapterHref(
                      chapter.id,
                      figureState,
                      figureState ? chapter.id : undefined,
                    )}
                    className="flex min-h-11 items-center gap-3 rounded-sm text-sm hover:text-primary focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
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
        </section>
      </main>
    </div>
  );
}
