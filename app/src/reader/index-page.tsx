import { Link, useLocation, useSearch } from 'wouter';
import { PublicationHeader } from '@/site/header';
import { Mark } from '@/site/mark';
import { getMscSubject, type MscSelection } from '@/content/msc';
import { BOOKS, SERIES, booksBySelection, parseMscSelection } from '@/catalog/lookup';
import { bookHref } from '@/catalog/routes';
import { SubjectFilter } from './subject-filter';

export default function BooksIndex() {
  const [, navigate] = useLocation();
  // The URL is the only copy of the filter, so links and Back/Forward stay in sync.
  const selection = parseMscSelection(useSearch());
  const selected = new Set(booksBySelection(selection).map(({ slug }) => slug));

  const select = (next: MscSelection | null) =>
    navigate(next ? `/?msc=${encodeURIComponent(next)}` : '/', { replace: true });

  const visibleSeries = Object.entries(SERIES).map(([seriesSlug, series]) => ({
    seriesSlug,
    series,
    books: BOOKS.filter((entry) => entry.series === series && selected.has(entry.slug)),
  })).filter(({ books }) => books.length > 0);

  return (
    <div className="min-h-screen bg-background text-foreground">
      <PublicationHeader />
      <main className="mx-auto max-w-6xl px-5 pt-6 pb-12 sm:px-8 sm:pb-16">
        <div className="mb-8 flex flex-col gap-4 border-b border-border pb-6 lg:flex-row lg:items-start lg:justify-between lg:gap-8">
          <section aria-labelledby="tessella-intro" className="max-w-3xl">
            <h1 id="tessella-intro" className="font-display text-3xl leading-tight sm:text-4xl">
              An interactive mathematical publication
            </h1>
            <p className="mt-2 text-base leading-relaxed text-muted-foreground">
              Read about mathematical ideas and explore them through live figures.
            </p>
          </section>
          <SubjectFilter selection={selection} onSelect={select} />
        </div>

        <section aria-label="Available books" className="space-y-12">
          {visibleSeries.map(({ seriesSlug, series, books }) => (
            <div key={series.title} className="grid gap-5 md:grid-cols-[16rem_minmax(0,1fr)] md:gap-10">
              <div>
                <Mark kind="series" slug={seriesSlug} className="mb-3 h-16 w-16" />
                <p className="font-mono text-xs uppercase tracking-[0.14em] text-muted-foreground">
                  Series
                </p>
                <h2 className="mt-1 font-display text-2xl leading-tight">
                  {series.title}
                </h2>
                <p className="mt-2 text-sm leading-relaxed text-muted-foreground">
                  {series.description}
                </p>
              </div>

              <div className="grid gap-4 lg:grid-cols-2">
                {books.map(({ slug, label, book }) => {
                  const primarySubject = getMscSubject(book.msc.primary);
                  return (
                    <article key={slug}>
                      <Link
                        href={bookHref(slug)}
                        aria-labelledby={`book-${slug}-label book-${slug}-title`}
                        className="group flex h-full items-start gap-4 rounded-lg border border-border bg-card p-4 transition-colors hover:border-primary/60 focus-visible:outline focus-visible:outline-2 focus-visible:outline-offset-2 focus-visible:outline-ring"
                      >
                        <div className="min-w-0 flex-1">
                          <p
                            id={`book-${slug}-label`}
                            className="font-mono text-[10px] uppercase tracking-[0.12em] text-muted-foreground"
                          >
                            {label}
                          </p>
                          <h3
                            id={`book-${slug}-title`}
                            className="mt-1.5 font-display text-xl leading-tight group-hover:text-primary sm:text-2xl"
                          >
                            {book.title}
                          </h3>
                          <p className="mt-2 text-sm leading-relaxed text-muted-foreground">
                            {book.description}
                          </p>
                          <p className="mt-3 inline-block rounded border border-border px-1.5 py-0.5 font-mono text-xs text-muted-foreground">
                            {primarySubject.code} · {primarySubject.shortLabel}
                          </p>
                        </div>
                        <Mark kind="book" slug={slug} className="h-14 w-14 sm:h-16 sm:w-16" />
                      </Link>
                    </article>
                  );
                })}
              </div>
            </div>
          ))}
        </section>
      </main>
    </div>
  );
}
