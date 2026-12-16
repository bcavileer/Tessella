import { Fragment, useState } from 'react';
import { Link } from 'wouter';
import { PageTitleBar, PublicationHeader } from '@/site/header';
import { SHARED_PATHS } from '@/catalog/routes';
import {
  LEAN_SOURCE_MODULES,
  filterLeanModules,
  groupLeanModules,
  leanModuleShortName,
  leanSourceHref,
} from './lean-source';

/** Directory of published Lean source modules, grouped by namespace. */
export default function ProofBrowserPage() {
  const [query, setQuery] = useState('');
  const filtered = filterLeanModules(LEAN_SOURCE_MODULES, query);
  const groups = groupLeanModules(filtered);

  return (
    <div className="min-h-screen bg-background text-foreground">
      <PublicationHeader />
      <PageTitleBar title="Proofs" />
      <main className="mx-auto max-w-6xl px-5 py-8 sm:px-8">
        <div className="max-w-4xl">
          <div className="flex flex-wrap items-center justify-between gap-3">
            <input
              type="search"
              aria-label="Filter modules"
              placeholder="Filter modules"
              value={query}
              onChange={(event) => setQuery(event.target.value)}
              className="h-9 w-full rounded-md border border-input bg-card px-3 text-sm focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring sm:max-w-sm"
            />
            <span className="font-mono text-xs text-muted-foreground">
              {filtered.length} {filtered.length === 1 ? 'module' : 'modules'}
            </span>
          </div>

          {groups.length === 0 ? (
            <p className="mt-8 text-sm text-muted-foreground">No matching modules.</p>
          ) : (
            groups.map(({ namespace, modules }) => (
              <section key={namespace} aria-label={namespace} className="mt-8 first:mt-6">
                <h2 className="border-b border-border pb-2 font-mono text-xs text-muted-foreground">
                  {namespace}
                </h2>
                <ul className="divide-y divide-border">
                  {modules.map((module) => (
                    <li key={module.name}>
                      <Link
                        href={leanSourceHref(module.path, undefined, SHARED_PATHS.proof)}
                        aria-label={`${leanModuleShortName(module.name)} ${module.path}`}
                        className="group flex flex-col gap-0.5 py-3 focus-visible:outline focus-visible:outline-2 focus-visible:outline-offset-2 focus-visible:outline-ring sm:flex-row sm:items-baseline sm:justify-between sm:gap-4"
                      >
                        <span className="font-medium text-foreground group-hover:text-primary">
                          {leanModuleShortName(module.name)}
                        </span>
                        <span className="break-words font-mono text-xs text-muted-foreground">
                          {module.path.split('/').map((part, index, parts) => (
                            <Fragment key={`${part}-${index}`}>
                              {part}
                              {index < parts.length - 1 && <>/<wbr /></>}
                            </Fragment>
                          ))}
                        </span>
                      </Link>
                    </li>
                  ))}
                </ul>
              </section>
            ))
          )}
        </div>
      </main>
    </div>
  );
}
