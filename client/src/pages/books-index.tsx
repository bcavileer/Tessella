import { ArrowRight } from 'lucide-react';
import { Link } from 'wouter';
import { PublicationHeader } from '@/components/shell/publication-header';
import { BOOKS } from '@/lib/book/books';

export default function BooksIndex() {
  return (
    <div className="min-h-screen bg-background text-foreground">
      <PublicationHeader />
      <main className="mx-auto max-w-6xl px-5 pt-5 pb-12 sm:px-8 sm:pb-16">
        <section aria-labelledby="tessella-intro" className="mb-6 max-w-3xl">
          <h1 id="tessella-intro" className="font-display text-3xl leading-tight sm:text-4xl">
            Tessella
          </h1>
          <p className="mt-3 text-base leading-relaxed text-muted-foreground">
            Tessella is an interactive mathematical publication. Read about mathematical ideas
            and explore them through live figures.
          </p>
        </section>
        <section aria-label="Available books" className="grid gap-5 md:grid-cols-2">
          {BOOKS.map((book) => (
            <article key={book.number}>
              <Link
                href={book.href}
                aria-labelledby={`book-${book.number}-label book-${book.number}-title`}
                className="group grid h-full grid-cols-[minmax(0,1fr)_auto] items-start gap-4 rounded-lg border border-border bg-card p-5 transition-colors hover:border-primary/60 focus-visible:outline focus-visible:outline-2 focus-visible:outline-offset-2 focus-visible:outline-ring"
              >
                <div>
                  <p id={`book-${book.number}-label`} className="font-mono text-xs uppercase tracking-[0.14em] text-muted-foreground">
                    {book.label}
                  </p>
                  <h2 id={`book-${book.number}-title`} className="mt-2 font-display text-2xl leading-tight group-hover:text-primary sm:text-3xl">
                    {book.title}
                  </h2>
                  <p className="mt-2 max-w-prose text-sm leading-relaxed text-muted-foreground">{book.description}</p>
                </div>
                <ArrowRight aria-hidden="true" className="mt-0.5 h-5 w-5 text-muted-foreground group-hover:text-primary group-focus-visible:text-primary" />
              </Link>
            </article>
          ))}
        </section>
      </main>
    </div>
  );
}
