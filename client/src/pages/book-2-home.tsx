import { Link } from 'wouter';
import { PublicationHeader } from '@/components/shell/publication-header';
import { BOOKS, BOOK_PATHS } from '@/lib/book/books';

const book2 = BOOKS[1];

export default function Book2Home() {
  return (
    <div className="min-h-screen bg-background text-foreground">
      <PublicationHeader book={2} />
      <main className="mx-auto max-w-6xl px-5 py-12 sm:px-8 sm:py-16">
        <section className="max-w-3xl border-b border-border pb-10">
          <p className="mb-3 font-mono text-xs uppercase tracking-[0.18em] text-muted-foreground">
            {book2.label}
          </p>
          <h1 className="font-display text-4xl leading-tight sm:text-6xl">{book2.title}</h1>
          <p className="mt-5 max-w-2xl text-lg leading-relaxed text-muted-foreground">
            {book2.description}
          </p>
          <p className="mt-4 max-w-2xl leading-relaxed">
            In the E8 explorer, 240 points from the eight-dimensional arrangement are projected
            onto a plane. They appear in eight rings of 30, making one of the arrangement’s
            symmetries visible.
          </p>
          <Link
            href={BOOK_PATHS.book2.e8}
            className="mt-6 inline-flex min-h-11 items-center rounded-md bg-primary px-4 text-sm font-medium text-primary-foreground hover:bg-primary/90 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          >
            Explore E8 in a plane
          </Link>
        </section>
      </main>
    </div>
  );
}
