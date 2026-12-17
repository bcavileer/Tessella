import { useEffect, useRef, useState } from 'react';
import { ChevronDown, X } from 'lucide-react';
import {
  formatMscText,
  getMscSubject,
  isMscArea,
  mscAreaLabel,
  type MscCode,
  type MscSelection,
} from '@/content/msc';
import { booksBySelection, getRelatedActiveMscCodes, searchActiveMsc } from '@/catalog/lookup';

const optionClass = (selected: boolean) =>
  `rounded px-2 py-1.5 text-left text-sm transition-colors focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring ${
    selected ? 'bg-primary text-primary-foreground' : 'hover:bg-accent hover:text-accent-foreground'
  }`;

function selectionTitle(selection: MscSelection): string {
  return isMscArea(selection) ? mscAreaLabel(selection) : getMscSubject(selection).shortLabel;
}

/**
 * Filter the catalog by MSC2020 subject. Lists only areas and codes that have
 * published books, grouped by area, so it stays navigable as the catalog grows.
 */
export function SubjectFilter({
  selection,
  onSelect,
}: {
  selection: MscSelection | null;
  onSelect: (next: MscSelection | null) => void;
}) {
  const detailsRef = useRef<HTMLDetailsElement>(null);
  const summaryRef = useRef<HTMLElement>(null);
  const searchRef = useRef<HTMLInputElement>(null);
  const [query, setQuery] = useState('');
  const areas = searchActiveMsc(query);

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

  const choose = (next: MscSelection | null) => {
    onSelect(next);
    if (detailsRef.current) detailsRef.current.open = false;
    summaryRef.current?.focus();
  };

  const select = (value: MscSelection) => choose(selection === value ? null : value);
  const related: readonly MscCode[] =
    selection && !isMscArea(selection) ? getRelatedActiveMscCodes(selection) : [];

  return (
    <section aria-label="Filter by MSC2020 subject" className="lg:max-w-[24rem] lg:shrink-0 lg:pt-1">
      <div className="flex flex-wrap items-center gap-2">
        <details
          ref={detailsRef}
          className="relative"
          onToggle={(event) => {
            if (event.currentTarget.open) searchRef.current?.focus();
            else setQuery('');
          }}
          onKeyDown={(event) => {
            if (event.key !== 'Escape' || !event.currentTarget.open) return;
            event.stopPropagation();
            summaryRef.current?.focus();
            event.currentTarget.open = false;
          }}
        >
          <summary
            ref={summaryRef}
            className="flex h-9 cursor-pointer list-none items-center gap-2 whitespace-nowrap rounded-md border border-border bg-background pl-2.5 pr-2 text-sm font-medium text-foreground hover:bg-accent focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring [&::-webkit-details-marker]:hidden"
          >
            Subjects
            <span className="font-mono text-xs font-normal text-muted-foreground">MSC2020</span>
            <ChevronDown aria-hidden="true" className="h-4 w-4 text-muted-foreground" />
          </summary>
          <div className="absolute left-0 top-full z-40 mt-2 w-[min(28rem,calc(100vw-2.5rem))] lg:left-auto lg:right-0 lg:w-[24rem] rounded-md border border-border bg-card text-card-foreground shadow-lg">
            <div className="border-b border-border p-2">
              <input
                ref={searchRef}
                type="search"
                value={query}
                onChange={(event) => setQuery(event.target.value)}
                aria-label="Search subjects"
                placeholder="Search subjects"
                className="h-9 w-full rounded-md border border-input bg-background px-3 text-sm focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
              />
            </div>
            <div className="max-h-[50dvh] space-y-3 overflow-y-auto p-2">
              {areas.length === 0 && (
                <p role="status" className="px-2 py-3 text-sm text-muted-foreground">
                  No subjects match “{query.trim()}”.
                </p>
              )}
              {areas.map(({ area, label, bookCount, codes }) => (
                <div key={area} role="group" aria-label={label} className="space-y-0.5">
                  <button
                    type="button"
                    aria-pressed={selection === area}
                    onClick={() => select(area)}
                    className={`flex w-full items-baseline gap-2 font-medium ${optionClass(selection === area)}`}
                  >
                    <span className="shrink-0 whitespace-nowrap font-mono text-xs">{area}</span>
                    <span>{label}</span>
                    <span className="ml-auto text-xs opacity-80">{bookCount}</span>
                  </button>
                  {codes.map(({ code, bookCount: count }) => (
                    <button
                      key={code}
                      type="button"
                      aria-pressed={selection === code}
                      title={formatMscText(getMscSubject(code).officialText)}
                      onClick={() => select(code)}
                      className={`ml-3 flex w-[calc(100%-0.75rem)] items-baseline gap-2 ${optionClass(selection === code)}`}
                    >
                      <span className="shrink-0 whitespace-nowrap font-mono text-xs">{code}</span>
                      <span>{getMscSubject(code).shortLabel}</span>
                      <span className="ml-auto text-xs opacity-80">{count}</span>
                    </button>
                  ))}
                </div>
              ))}
            </div>
            <p className="border-t border-border px-3 py-2 text-[11px] leading-snug text-muted-foreground">
              Subject text:{' '}
              <a
                href="https://msc2020.org/"
                target="_blank"
                rel="noreferrer"
                className="underline underline-offset-2 hover:text-foreground"
              >
                MSC2020
              </a>{' '}
              © Mathematical Reviews and zbMATH Open,{' '}
              <a
                href="https://creativecommons.org/licenses/by-nc-sa/4.0/"
                target="_blank"
                rel="noreferrer"
                className="underline underline-offset-2 hover:text-foreground"
              >
                CC BY-NC-SA 4.0
              </a>
            </p>
          </div>
        </details>

        {selection ? (
          <button
            type="button"
            onClick={() => choose(null)}
            aria-label={`Clear subject filter ${selection}`}
            className="inline-flex h-9 items-center gap-2 rounded-md border border-primary bg-accent px-2.5 text-sm text-accent-foreground hover:bg-accent/80 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          >
            <span className="font-mono text-xs">{selection}</span>
            <span>{selectionTitle(selection)}</span>
            <X aria-hidden="true" className="h-4 w-4" />
          </button>
        ) : null}
      </div>

      {selection && (
        <p className="mt-2 flex flex-wrap items-center gap-x-3 gap-y-1 text-xs text-muted-foreground">
          <span>
            <strong className="font-mono text-foreground">{selection}</strong>
            {' — '}
            {isMscArea(selection)
              ? mscAreaLabel(selection)
              : formatMscText(getMscSubject(selection).officialText)}
            {' · '}
            {booksBySelection(selection).length} {booksBySelection(selection).length === 1 ? 'book' : 'books'}
          </span>
          {related.length > 0 && (
            <span className="flex flex-wrap items-center gap-1.5">
              Related:
              {related.map((code) => (
                <button
                  key={code}
                  type="button"
                  onClick={() => onSelect(code)}
                  className="font-mono text-primary underline underline-offset-4 hover:text-primary/80 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
                >
                  {code}
                </button>
              ))}
            </span>
          )}
        </p>
      )}
    </section>
  );
}
