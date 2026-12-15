import { useEffect, useRef } from 'react';
import { Check, ChevronDown } from 'lucide-react';
import { Link } from 'wouter';
import { useTheme } from '@/hooks/use-theme';
import { BOOKS, BOOK_PATHS, type BookNumber } from '@/lib/book/books';
import { chaptersHref, lensHref } from '@/lib/book/book-1';
import type { TilingState } from '@/types/tiling';

export type PublicationLens = 'Chapters' | 'Explore' | 'Proof Scope';

const pickerTrigger = 'h-9 cursor-pointer rounded-md border border-border bg-background text-sm font-medium text-foreground hover:bg-accent focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring';

export function BookPicker({ book }: { book?: BookNumber }) {
  const detailsRef = useRef<HTMLDetailsElement>(null);
  const summaryRef = useRef<HTMLElement>(null);
  const current = BOOKS.find(({ number }) => number === book);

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

  return (
    <nav aria-label="Books" className="shrink-0">
      <details
        ref={detailsRef}
        className="relative"
        onKeyDown={(event) => {
          if (event.key !== 'Escape' || !event.currentTarget.open) return;
          event.stopPropagation();
          summaryRef.current?.focus();
          event.currentTarget.open = false;
        }}
      >
        <summary
          ref={summaryRef}
          className={`${pickerTrigger} flex list-none items-center gap-2 whitespace-nowrap pl-2.5 pr-2 [&::-webkit-details-marker]:hidden`}
        >
          {current?.label ?? 'Books'}
          <ChevronDown aria-hidden="true" className="h-4 w-4 text-muted-foreground" />
        </summary>
        <ul className="absolute right-0 top-full z-50 mt-2 max-h-[50dvh] w-[min(21rem,calc(100vw-2rem))] space-y-1 overflow-y-auto rounded-md border border-border bg-card p-2 text-card-foreground shadow-lg">
          {BOOKS.map(({ number, label, title, href }) => (
            <li key={number}>
              <Link
                href={href}
                aria-current={book === number ? 'true' : undefined}
                onClick={() => {
                  summaryRef.current?.focus();
                  if (detailsRef.current) detailsRef.current.open = false;
                }}
                className="flex min-h-11 items-center gap-3 rounded-sm px-3 py-2 text-sm hover:bg-accent hover:text-accent-foreground focus-visible:bg-accent focus-visible:text-accent-foreground focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring focus-visible:outline-offset-[-2px]"
              >
                <span>{label} — {title}</span>
                {book === number && <Check aria-hidden="true" className="ml-auto h-4 w-4 shrink-0" />}
              </Link>
            </li>
          ))}
        </ul>
      </details>
    </nav>
  );
}

export function PublicationLensSwitcher({
  lens,
  state,
  figureId,
}: {
  lens: PublicationLens;
  state: TilingState;
  figureId?: string;
}) {
  const links: { label: PublicationLens; href: string }[] = [
    { label: 'Chapters', href: chaptersHref(state, figureId) },
    { label: 'Explore', href: lensHref(BOOK_PATHS.book1.explore, state, figureId) },
    { label: 'Proof Scope', href: lensHref(BOOK_PATHS.book1.proof, state, figureId) },
  ];

  return (
    <nav aria-label="Lenses" className="grid grid-cols-3 gap-1 sm:flex sm:items-center">
      {links.map(({ label, href }) => (
        <Link
          key={label}
          href={href}
          aria-current={lens === label ? 'page' : undefined}
          className={`inline-flex h-9 items-center justify-center whitespace-nowrap rounded-md px-1 text-sm sm:px-3 transition-colors focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring ${
            lens === label
              ? 'bg-primary text-primary-foreground'
              : 'text-muted-foreground hover:bg-accent hover:text-accent-foreground'
          }`}
        >
          {label}
        </Link>
      ))}
    </nav>
  );
}

export function PublicationHeader({
  book,
  lens,
  state,
  figureId,
  title,
  children,
}: {
  book?: BookNumber;
  lens?: PublicationLens;
  state?: TilingState;
  figureId?: string;
  title?: string;
  children?: React.ReactNode;
}) {
  const { preference, changePreference } = useTheme();

  return (
    <header className="sticky top-0 z-30 shrink-0 border-b border-border bg-card/95 backdrop-blur">
      <div className="mx-auto flex max-w-6xl flex-wrap items-center gap-x-3 gap-y-1 px-5 py-1.5 sm:px-8">
        <Link href="/" className="flex shrink-0 items-center gap-2 text-foreground">
          <img
            src={`${import.meta.env.BASE_URL}tessella-mark.svg`}
            alt=""
            className="h-6 w-6 object-contain dark:hidden"
          />
          <img
            src={`${import.meta.env.BASE_URL}tessella-mark-dark.svg`}
            alt=""
            className="hidden h-6 w-6 object-contain dark:block"
          />
          <span className="font-display text-lg leading-tight">Tessella</span>
        </Link>
        {lens && state && (
          <div className="order-last min-w-0 basis-full md:order-none md:flex-1">
            {title && <p className="truncate text-sm font-medium text-foreground">{title}</p>}
            <PublicationLensSwitcher lens={lens} state={state} figureId={figureId} />
          </div>
        )}
        <div className="ml-auto flex items-center gap-2">
          {children}
          <div className="relative">
            <select
              aria-label="Theme"
              value={preference}
              onChange={(event) => {
                const value = event.target.value;
                if (value === 'system' || value === 'light' || value === 'dark') changePreference(value);
              }}
              className="peer absolute inset-0 z-10 h-full w-full cursor-pointer opacity-0"
            >
              <option value="system">System</option>
              <option value="light">Light</option>
              <option value="dark">Dark</option>
            </select>
            <span
              aria-hidden="true"
              className={`${pickerTrigger} flex items-center gap-2 pl-2.5 pr-2 peer-hover:bg-accent peer-focus-visible:outline peer-focus-visible:outline-2 peer-focus-visible:outline-ring`}
            >
              Theme
              <ChevronDown className="h-4 w-4 text-muted-foreground" />
            </span>
          </div>
          <BookPicker book={book} />
        </div>
      </div>
    </header>
  );
}

export const titleBarClass = 'shrink-0 border-b border-border bg-card';
export const titleBarInnerClass = 'mx-auto flex min-h-16 max-w-6xl items-center gap-3 px-5 py-2 sm:px-8';
export const titleClass = 'font-display text-xl leading-tight text-foreground sm:text-2xl';
export const subtitleClass = 'text-xs text-muted-foreground sm:text-sm';

export function PageTitleBar({ title, subtitle }: { title: string; subtitle?: string }) {
  return (
    <div className={titleBarClass}>
      <div className={titleBarInnerClass}>
        <div className="min-w-0 flex-1">
          <h1 className={titleClass}>{title}</h1>
          {subtitle && <p className={`max-w-prose ${subtitleClass}`}>{subtitle}</p>}
        </div>
      </div>
    </div>
  );
}
