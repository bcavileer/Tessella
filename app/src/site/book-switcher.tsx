import { useEffect, useRef, useState } from 'react';
import { Check, ChevronDown, ChevronRight } from 'lucide-react';
import { Link, useLocation } from 'wouter';
import { BOOKS, SERIES, getBook, searchBooks } from '@/catalog/lookup';
import { bookHref } from '@/catalog/routes';
import { Mark } from './mark';

const focusRing = 'focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring focus-visible:outline-offset-[-2px]';
const trigger = `h-9 cursor-pointer rounded-md border border-border bg-background text-sm font-medium text-foreground hover:bg-accent ${focusRing}`;

/** Quick switcher between books. The index remains the place to browse them all. */
export function BookSwitcher({ book }: { book?: string }) {
  const [, navigate] = useLocation();
  const detailsRef = useRef<HTMLDetailsElement>(null);
  const summaryRef = useRef<HTMLElement>(null);
  const inputRef = useRef<HTMLInputElement>(null);
  const panelRef = useRef<HTMLDivElement>(null);
  const current = book ? getBook(book) : undefined;
  const [query, setQuery] = useState('');
  const [toggled, setToggled] = useState<ReadonlySet<string>>(new Set());

  useEffect(() => {
    const closeOnOutsideInteraction = (event: Event) => {
      const details = detailsRef.current;
      if (details?.open && !event.composedPath().includes(details)) details.open = false;
    };
    document.addEventListener('pointerdown', closeOnOutsideInteraction);
    document.addEventListener('focusin', closeOnOutsideInteraction);
    return () => {
      document.removeEventListener('pointerdown', closeOnOutsideInteraction);
      document.removeEventListener('focusin', closeOnOutsideInteraction);
    };
  }, []);

  const matches = new Set(searchBooks(query).map(({ slug }) => slug));
  const searching = query.trim() !== '';
  const defaultOpen = (title: string) =>
    (current ? current.series.title === title : Object.values(SERIES)[0].title === title);
  const isOpen = (title: string) => searching || defaultOpen(title) !== toggled.has(title);
  const groups = Object.values(SERIES).map((series) => ({
    series,
    books: BOOKS.filter((entry) => entry.series === series && matches.has(entry.slug)),
  })).filter(({ books }) => books.length > 0);

  const close = () => {
    if (detailsRef.current) detailsRef.current.open = false;
    setQuery('');
    setToggled(new Set());
  };

  const toggleSeries = (title: string) =>
    setToggled((previous) => {
      const next = new Set(previous);
      if (!next.delete(title)) next.add(title);
      return next;
    });

  const focusables = () =>
    Array.from(panelRef.current?.querySelectorAll<HTMLElement>('input, [data-switcher-item]') ?? []);

  const move = (from: HTMLElement, step: 1 | -1) => {
    const items = focusables();
    items[items.indexOf(from) + step]?.focus();
  };

  return (
    <nav aria-label="Books" className="min-w-0 flex-1 sm:flex-none">
      <details
        ref={detailsRef}
        className="sm:relative"
        onToggle={(event) => {
          if (event.currentTarget.open) inputRef.current?.focus();
        }}
        onKeyDown={(event) => {
          if (event.key !== 'Escape' || !event.currentTarget.open) return;
          event.stopPropagation();
          summaryRef.current?.focus();
          close();
        }}
      >
        <summary
          ref={summaryRef}
          className={`${trigger} flex w-fit max-w-full list-none items-center gap-2 whitespace-nowrap pl-2.5 pr-2 [&::-webkit-details-marker]:hidden`}
        >
          <span className="min-w-0 truncate sm:max-w-[16rem]">
            {current ? `${current.label} · ${current.book.title}` : 'Books'}
          </span>
          <ChevronDown aria-hidden="true" className="h-4 w-4 shrink-0 text-muted-foreground" />
        </summary>
        <div
          ref={panelRef}
          className="absolute inset-x-5 top-full z-50 mt-2 rounded-md border border-border bg-card text-card-foreground shadow-lg sm:inset-x-auto sm:left-0 sm:w-[22rem]"
        >
          <div className="border-b border-border p-2">
            <input
              ref={inputRef}
              type="search"
              aria-label="Search books"
              placeholder="Search books"
              value={query}
              onChange={(event) => setQuery(event.target.value)}
              onKeyDown={(event) => {
                if (event.key === 'ArrowDown') {
                  event.preventDefault();
                  move(event.currentTarget, 1);
                } else if (event.key === 'Enter') {
                  const first = groups[0]?.books[0];
                  if (first && searching) {
                    event.preventDefault();
                    navigate(bookHref(first.slug));
                    close();
                  }
                }
              }}
              className={`h-9 w-full rounded-md border border-input bg-background px-3 text-sm ${focusRing}`}
            />
          </div>
          <div
            className="max-h-[50dvh] overflow-y-auto p-2"
            onKeyDown={(event) => {
              if (event.key !== 'ArrowDown' && event.key !== 'ArrowUp') return;
              event.preventDefault();
              move(event.target as HTMLElement, event.key === 'ArrowDown' ? 1 : -1);
            }}
          >
            {groups.length === 0 && (
              <p className="px-3 py-2 text-sm text-muted-foreground">No matching books</p>
            )}
            {groups.map(({ series, books }) => {
              const open = isOpen(series.title);
              return (
                <section key={series.title} aria-label={series.title} className="space-y-1 py-1">
                  <button
                    type="button"
                    data-switcher-item
                    aria-expanded={open}
                    disabled={searching}
                    onClick={() => toggleSeries(series.title)}
                    className={`flex min-h-9 w-full items-center gap-2 rounded-sm px-3 text-left font-mono text-[11px] uppercase tracking-[0.12em] text-muted-foreground hover:bg-accent hover:text-accent-foreground disabled:pointer-events-none ${focusRing}`}
                  >
                    {open ? <ChevronDown aria-hidden="true" className="h-3.5 w-3.5 shrink-0" /> : <ChevronRight aria-hidden="true" className="h-3.5 w-3.5 shrink-0" />}
                    <span>{series.title}</span>
                  </button>
                  {open && (
                    <ul className="space-y-1">
                      {books.map(({ slug, label, book: entry }) => (
                        <li key={slug}>
                          <Link
                            href={bookHref(slug)}
                            data-switcher-item
                            aria-current={book === slug ? 'true' : undefined}
                            onClick={close}
                            className={`flex min-h-11 items-center gap-3 rounded-sm px-3 py-2 text-sm hover:bg-accent hover:text-accent-foreground focus-visible:bg-accent focus-visible:text-accent-foreground ${focusRing}`}
                          >
                            <Mark kind="book" slug={slug} className="h-6 w-6" />
                            <span>{label} — {entry.title}</span>
                            {book === slug && <Check aria-hidden="true" className="ml-auto h-4 w-4 shrink-0" />}
                          </Link>
                        </li>
                      ))}
                    </ul>
                  )}
                </section>
              );
            })}
          </div>
        </div>
      </details>
    </nav>
  );
}
