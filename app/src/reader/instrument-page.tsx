import { lazy, Suspense, type ComponentType, type LazyExoticComponent } from 'react';
import { useSearch } from 'wouter';
import { getBook } from '@/catalog/lookup';
import { INSTRUMENTS } from '@/content/instruments';
import type { InstrumentSlug } from '@/content/types';
import { PublicationHeader } from '@/site/header';
import NotFound from '@/site/not-found';

const INSTRUMENT_PAGES: Record<InstrumentSlug, LazyExoticComponent<ComponentType>> = {
  'tiling-workbench': lazy(() => import('@/workbench/workbench-page')),
  'e8-explorer': lazy(() => import('@/content/geometry/e8/explorer/page')),
  '600-cell-sections': lazy(() => import('@/content/geometry/e8/explorer/cell600-page')),
};

export function hasInstrumentPage(key: string): key is InstrumentSlug {
  return Object.hasOwn(INSTRUMENT_PAGES, key);
}

/** Hosts a standalone instrument under the shared header. */
export default function InstrumentPage({ instrument }: { instrument: string }) {
  const search = useSearch();
  const params = new URLSearchParams(search);
  if (!hasInstrumentPage(instrument)) return <NotFound />;

  const metadata = INSTRUMENTS[instrument];
  const Page = INSTRUMENT_PAGES[instrument];
  const requestedBook = getBook(params.get('book') ?? '');
  const entry = requestedBook?.book.instruments?.includes(instrument) ? requestedBook : undefined;

  return (
    <div className="flex h-screen min-h-[500px] flex-col bg-background text-foreground">
      <PublicationHeader book={entry?.slug} />
      <Suspense fallback={<p role="status">Loading {metadata.title}...</p>}>
        <Page />
      </Suspense>
    </div>
  );
}
