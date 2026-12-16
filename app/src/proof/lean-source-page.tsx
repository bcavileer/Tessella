import { useEffect, useMemo, useState } from 'react';
import { ArrowLeft } from 'lucide-react';
import { Link, useParams, useRouter } from 'wouter';
import { PageTitleBar, PublicationHeader } from '@/site/header';
import { chapterFromPath } from '@/catalog/lookup';
import {
  leanSourceReturnHref,
  leanSourceReturnLabel,
  loadLeanSource,
  splitLeanSourceLines,
  type LeanSourceDocument,
} from './lean-source';
import { canReturnByHistory } from '@/site/scroll';

type SourceState =
  | { status: 'loading' }
  | { status: 'loaded'; document: LeanSourceDocument }
  | { status: 'error'; message: string };

export default function LeanSourcePage() {
  const { module = '' } = useParams<{ module: string }>();
  const router = useRouter();
  // The return URL is nested in the query, so it must not be decoded before URLSearchParams.
  const search = new URLSearchParams(router.searchHook(router));
  const theorem = search.get('theorem') ?? undefined;
  const returnTo = leanSourceReturnHref(search.get('returnTo'));
  const [state, setState] = useState<SourceState>({ status: 'loading' });

  useEffect(() => {
    let cancelled = false;
    setState({ status: 'loading' });
    void loadLeanSource(module).then(
      (document) => {
        if (!cancelled) setState({ status: 'loaded', document });
      },
      (error: unknown) => {
        if (!cancelled) {
          setState({
            status: 'error',
            message: error instanceof Error ? error.message : 'Could not load Lean source.',
          });
        }
      },
    );
    return () => {
      cancelled = true;
    };
  }, [module]);

  const matchingDeclarations = state.status === 'loaded' && theorem
    ? state.document.declarations.filter((declaration) =>
      declaration.name === theorem || declaration.name.endsWith(`.${theorem}`)
    )
    : [];
  const declaration = matchingDeclarations.length === 1 ? matchingDeclarations[0] : undefined;
  const lines = useMemo(
    () => state.status === 'loaded' ? splitLeanSourceLines(state.document.segments) : [],
    [state],
  );
  const title = theorem ?? module.split('.').at(-1) ?? 'Lean source';
  const path = state.status === 'loaded' ? state.document.path : module.replaceAll('.', '/') + '.lean';

  return (
    <div className="min-h-screen bg-background text-foreground">
      <PublicationHeader book={chapterFromPath(returnTo.split(/[?#]/)[0])?.book.slug} />
      <PageTitleBar title={title} subtitle={path} />
      <main className="mx-auto max-w-6xl px-5 pb-20 pt-6 sm:px-8">
        <Link
          href={returnTo}
          onClick={(event) => {
            if (!canReturnByHistory(event.currentTarget.href)) return;
            event.preventDefault();
            window.history.back();
          }}
          className="fixed bottom-4 left-5 z-40 inline-flex min-h-11 items-center gap-2 rounded-md border border-border bg-card px-3 text-sm font-medium text-primary shadow-md hover:bg-accent focus-visible:outline focus-visible:outline-2 focus-visible:outline-offset-2 focus-visible:outline-ring sm:left-8"
        >
          <ArrowLeft aria-hidden="true" className="h-4 w-4" />
          {leanSourceReturnLabel(returnTo)}
        </Link>
        {state.status === 'loading' && <p role="status" data-scroll-pending className="text-sm text-muted-foreground">Loading Lean source…</p>}
        {state.status === 'error' && <p role="alert" className="text-sm text-destructive">{state.message}</p>}
        {state.status === 'loaded' && theorem && matchingDeclarations.length === 0 && (
          <p role="status" className="mb-3 text-sm text-muted-foreground">
            Declaration <code className="font-mono">{theorem}</code> was not found in this module.
          </p>
        )}
        {state.status === 'loaded' && theorem && matchingDeclarations.length > 1 && (
          <p role="alert" className="mb-3 text-sm text-destructive">
            Declaration <code className="font-mono">{theorem}</code> is ambiguous in this module.
          </p>
        )}
        {state.status === 'loaded' && (
          <ol aria-label={`Lean source for ${path}`} className="lean-source">
            {lines.map((segments, index) => {
              const line = index + 1;
              const highlighted = declaration !== undefined
                && line >= declaration.startLine
                && line <= declaration.endLine;
              return (
                <li
                  key={line}
                  data-scroll-landing={declaration?.startLine === line ? '' : undefined}
                  className={`lean-source-line ${highlighted ? 'is-highlighted' : ''}`}
                >
                  <span aria-hidden="true" className="lean-source-line-number">{line}</span>
                  <code>
                    {segments.map((segment, partIndex) => (
                      <span
                        key={`${partIndex}-${segment.text}`}
                        className={segment.className ? `lean-token lean-token-${segment.className}` : undefined}
                      >
                        {segment.text}
                      </span>
                    ))}
                  </code>
                </li>
              );
            })}
          </ol>
        )}
      </main>
    </div>
  );
}
