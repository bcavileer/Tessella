import { useState } from 'react';
import { ChevronRight } from 'lucide-react';
import { Link } from 'wouter';
import { PageTitleBar, PublicationHeader } from '@/site/header';
import { SHARED_PATHS } from '@/catalog/routes';
import { leanSourceHref } from './lean-source';
import {
  HEADLINE_THEOREMS,
  filterHeadlineTheorems,
  groupHeadlineTheorems,
} from './proof-ledger';

const ASSURANCE_LABELS = {
  exactModel: 'Exact model',
  runtimeCorrespondence: 'Runtime correspondence',
} as const;

export default function ProofBrowserPage() {
  const [query, setQuery] = useState('');
  const filtered = filterHeadlineTheorems(HEADLINE_THEOREMS, query);
  const groups = groupHeadlineTheorems(filtered);

  return (
    <div className="min-h-screen bg-background text-foreground">
      <PublicationHeader />
      <PageTitleBar title="Proofs" />
      <main className="mx-auto max-w-6xl px-5 py-8 sm:px-8">
        <div className="max-w-4xl">
          <div className="flex flex-wrap items-center justify-between gap-3">
            <input
              type="search"
              aria-label="Filter theorems"
              placeholder="Filter theorems"
              value={query}
              onChange={(event) => setQuery(event.target.value)}
              className="h-9 w-full rounded-md border border-input bg-card px-3 text-sm focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring sm:max-w-sm"
            />
            <span className="font-mono text-xs text-muted-foreground">
              {filtered.length} {filtered.length === 1 ? 'theorem' : 'theorems'}
            </span>
          </div>

          {groups.length === 0 ? (
            <p className="mt-8 text-sm text-muted-foreground">No matching theorems.</p>
          ) : (
            groups.map(({ namespace, module, path, theorems }) => (
              <section key={module} aria-label={`${namespace}: ${module}`} className="mt-6">
                <details open={query.trim().length > 0} className="group border-b border-border py-3">
                  <summary className="flex cursor-pointer list-none items-start gap-2 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring [&::-webkit-details-marker]:hidden">
                    <ChevronRight aria-hidden="true" className="mt-0.5 h-4 w-4 shrink-0 text-muted-foreground group-open:rotate-90" />
                    <span className="min-w-0 flex-1 break-words font-mono text-sm text-foreground">{module}</span>
                    <span className="shrink-0 whitespace-nowrap pt-0.5 font-mono text-xs text-muted-foreground">
                      {theorems.length} {theorems.length === 1 ? 'theorem' : 'theorems'}
                    </span>
                  </summary>
                  <ul className="mt-2 divide-y divide-border border-t border-border">
                    {theorems.map((theorem) => (
                      <li key={`${theorem.module}.${theorem.name}`} className="flex flex-wrap items-baseline justify-between gap-x-4 gap-y-1 py-2">
                        <Link
                          href={leanSourceHref(path, theorem.name, SHARED_PATHS.proof)}
                          className="min-w-0 flex-1 [overflow-wrap:anywhere] font-mono text-sm text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
                        >
                          {theorem.name}
                        </Link>
                        <span className="text-xs text-muted-foreground">
                          {ASSURANCE_LABELS[theorem.assurance]}
                        </span>
                      </li>
                    ))}
                  </ul>
                </details>
              </section>
            ))
          )}
        </div>
      </main>
    </div>
  );
}
