import { lazy, Suspense, type ComponentType, type LazyExoticComponent } from 'react';
import { PublicationHeader } from '@/site/header';
import NotFound from '@/site/not-found';
import { getBook } from '@/catalog/lookup';

// A book names an instrument by key; the component that implements it lives here,
// so books that share an instrument (the tiling workbench) share one component.
const INSTRUMENT_PAGES: Record<string, LazyExoticComponent<ComponentType<{ bookSlug: string }>>> = {
  workbench: lazy(() => import('@/workbench/workbench-page')),
  explorer: lazy(() => import('@/content/higher-dimensions/e8/explorer/page')),
};

export function hasInstrumentPage(key: string): boolean {
  return key in INSTRUMENT_PAGES;
}

/** Hosts a book's interactive instrument under the shared header. */
export default function InstrumentPage({ bookSlug, instrument }: { bookSlug: string; instrument: string }) {
  const entry = getBook(bookSlug);
  const declared = entry?.book.instruments?.[instrument];
  const Page = declared && hasInstrumentPage(instrument) ? INSTRUMENT_PAGES[instrument] : undefined;
  if (!entry || !declared || !Page) return <NotFound />;

  return (
    <div className="flex h-screen min-h-[500px] flex-col bg-background text-foreground">
      <PublicationHeader book={entry.slug} />
      <Suspense fallback={<p role="status">Loading {declared.title}...</p>}>
        <Page bookSlug={entry.slug} />
      </Suspense>
    </div>
  );
}
