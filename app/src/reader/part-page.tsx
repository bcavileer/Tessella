import { Link } from 'wouter';
import { PageTitleBar, PublicationHeader } from '@/site/header';
import NotFound from '@/site/not-found';
import { figureToTilingState, getBook, getPart, partChapters } from '@/catalog/lookup';
import { bookHref, chapterHref } from '@/catalog/routes';
import { readPermalink } from '@/tilings/scene/permalink';

export default function PartPage({ bookSlug, partKey }: { bookSlug: string; partKey: string }) {
  const book = getBook(bookSlug);
  const part = book && getPart(bookSlug, partKey);
  if (!book || !part) return <NotFound />;
  const state = readPermalink(window.location.search).state;

  return (
    <div className="min-h-screen bg-background text-foreground">
      <PublicationHeader book={book.slug} />
      <PageTitleBar title={`Part ${part.number}: ${part.part.title}`} subtitle={part.part.intro} />
      <main className="mx-auto max-w-4xl px-5 py-8 sm:px-8">
        <nav aria-label="Book location" className="mb-6 text-sm">
          <Link
            href={bookHref(book.slug)}
            className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          >
            {book.label}: {book.book.title}
          </Link>
        </nav>
        <section aria-labelledby="part-chapters">
          <h2 id="part-chapters" className="mb-4 font-display text-2xl">Chapters</h2>
          <ol className="divide-y divide-border rounded-lg border border-border bg-card px-4">
            {partChapters(part).map(({ name, number, chapter }) => {
              const pinned = chapter.figure ? figureToTilingState(chapter.figure) : undefined;
              return (
                <li key={name} className="py-2">
                  <Link
                    href={chapterHref(book.slug, name, pinned, pinned ? name : undefined)}
                    className="flex min-h-11 items-center gap-3 rounded-sm text-sm hover:text-primary focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
                  >
                    <span className="font-mono text-xs text-muted-foreground">{number}</span>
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
