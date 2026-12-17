import { Link } from 'wouter';
import { PageTitleBar, PublicationHeader } from '@/site/header';
import { Mark } from '@/site/mark';
import NotFound from '@/site/not-found';
import { bookParts, figureToTilingState, getBook, partChapters, resolveFigureRef } from '@/catalog/lookup';
import { chapterHref, instrumentHref, partHref } from '@/catalog/routes';
import { readPermalink } from '@/tilings/scene/permalink';
import { INSTRUMENTS } from '@/content/instruments';

export default function BookPage({ bookSlug }: { bookSlug: string }) {
  const entry = getBook(bookSlug);
  if (!entry) return <NotFound />;

  const { book, series, label, slug } = entry;
  const parts = bookParts(book);
  const instruments = (book.instruments ?? []).map((instrument) => [instrument, INSTRUMENTS[instrument]] as const);
  const state = readPermalink(window.location.search).state;
  const figure = resolveFigureRef(window.location.search, slug);
  const figureName = figure.book?.slug === slug ? figure.chapter?.name : undefined;

  return (
    <div className="min-h-screen bg-background text-foreground">
      <PublicationHeader book={slug} />
      <PageTitleBar
        title={`${label}: ${book.title}`}
        subtitle={book.description}
        mark={<Mark kind="book" slug={slug} className="h-12 w-12 sm:h-14 sm:w-14" />}
      />
      <main className="mx-auto max-w-6xl px-5 py-8 sm:px-8">
        <nav aria-label="Book location" className="mb-6 text-sm text-muted-foreground">
          <Link
            href="/"
            className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          >
            {series.title}
          </Link>
        </nav>

        {instruments.map(([instrumentSlug, instrument]) => (
          <section key={instrumentSlug} className="mb-6 max-w-3xl rounded-lg border border-border bg-card p-6 shadow-sm">
            <p className="max-w-2xl leading-relaxed">{instrument.description}</p>
            <Link
              href={instrumentHref(instrumentSlug, undefined, { book: slug })}
              className="mt-5 inline-flex min-h-11 items-center rounded-md bg-primary px-4 text-sm font-medium text-primary-foreground hover:bg-primary/90 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
            >
              {instrument.title}
            </Link>
          </section>
        ))}

        {parts.length > 0 && (
          <section aria-labelledby="book-contents">
            <h2 id="book-contents" className="mb-6 font-display text-3xl">Contents</h2>
            <div className="grid gap-5 md:grid-cols-2">
              {parts.map((part) => (
                <article key={part.key} className="rounded-lg border border-border bg-card p-5 shadow-sm">
                  <Link
                    href={partHref(slug, part.key)}
                    className="font-mono text-xs uppercase tracking-[0.14em] text-muted-foreground hover:text-primary focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
                  >
                    Part {part.number}
                  </Link>
                  <h3 className="mt-1 font-display text-2xl">
                    <Link href={partHref(slug, part.key)}>{part.part.title}</Link>
                  </h3>
                  <ol className="mt-4 divide-y divide-border">
                    {partChapters(part).map(({ name, number, chapter }) => {
                      const pinned = chapter.figure ? figureToTilingState(chapter.figure) : undefined;
                      return (
                        <li key={name} className="py-2">
                          <Link
                            href={chapterHref(slug, name, pinned, pinned ? name : undefined)}
                            className="flex min-h-10 items-center gap-3 rounded-sm text-sm hover:text-primary focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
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
                </article>
              ))}
            </div>
          </section>
        )}
      </main>
    </div>
  );
}
