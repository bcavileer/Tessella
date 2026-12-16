import { useEffect, useMemo, useRef, useState } from 'react';
import { ArrowLeft, X } from 'lucide-react';
import { Link, useParams, useRouter } from 'wouter';
import { PageTitleBar, PublicationHeader } from '@/site/header';
import { chapterFromPath } from '@/catalog/lookup';
import {
  LEAN_SOURCE_MODULES,
  leanSourceReturnHref,
  leanSourceReturnLabel,
  loadLeanSource,
  loadLeanTactics,
  splitLeanSourceLines,
  type LeanSourceDocument,
  type LeanSourceHover,
  type LeanSourceSegment,
  type LeanSourceTactic,
} from './lean-source';
import { canReturnByHistory } from '@/site/scroll';

type SourceState =
  | { status: 'loading' }
  | { status: 'loaded'; document: LeanSourceDocument }
  | { status: 'error'; message: string };

type TacticLoadState =
  | { status: 'idle' }
  | { status: 'loading' }
  | { status: 'loaded'; tactic: LeanSourceTactic }
  | { status: 'error'; message: string };

interface ActiveInspection {
  line: number;
  label: string;
  hover?: LeanSourceHover;
  tacticId?: number;
}

function formatHoverTitle(hover: LeanSourceHover): string {
  const parts: string[] = [];
  if (hover.name && hover.signature) parts.push(`${hover.name} : ${hover.signature}`);
  else if (hover.name) parts.push(hover.name);
  else if (hover.signature) parts.push(hover.signature);
  if (hover.docs) parts.push(hover.docs);
  return parts.join('\n');
}

export default function LeanSourcePage() {
  const { module = '' } = useParams<{ module: string }>();
  const router = useRouter();
  // The return URL is nested in the query, so it must not be decoded before URLSearchParams.
  const search = new URLSearchParams(router.searchHook(router));
  const theorem = search.get('theorem') ?? undefined;
  const returnTo = leanSourceReturnHref(search.get('returnTo'));
  const [state, setState] = useState<SourceState>({ status: 'loading' });
  const [inspection, setInspection] = useState<ActiveInspection | null>(null);
  const [tacticState, setTacticState] = useState<TacticLoadState>({ status: 'idle' });
  const [activeTokenKey, setActiveTokenKey] = useState<string | null>(null);
  const listRef = useRef<HTMLOListElement | null>(null);

  useEffect(() => {
    let cancelled = false;
    setState({ status: 'loading' });
    setInspection(null);
    setTacticState({ status: 'idle' });
    setActiveTokenKey(null);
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

  useEffect(() => {
    if (inspection?.tacticId == null) {
      setTacticState({ status: 'idle' });
      return;
    }
    const targetId = inspection.tacticId;
    let cancelled = false;
    setTacticState({ status: 'loading' });
    void loadLeanTactics(module).then(
      (tactics) => {
        if (cancelled) return;
        const tactic = tactics[targetId];
        if (!tactic) {
          setTacticState({ status: 'error', message: 'Proof state was not found for this token.' });
        } else {
          setTacticState({ status: 'loaded', tactic });
        }
      },
      (error: unknown) => {
        if (!cancelled) {
          setTacticState({
            status: 'error',
            message: error instanceof Error ? error.message : 'Could not load proof state.',
          });
        }
      },
    );
    return () => {
      cancelled = true;
    };
  }, [module, inspection?.tacticId]);

  useEffect(() => {
    if (!inspection) return;
    const onKeyDown = (event: KeyboardEvent) => {
      if (event.key === 'Escape') setInspection(null);
    };
    window.addEventListener('keydown', onKeyDown);
    return () => window.removeEventListener('keydown', onKeyDown);
  }, [inspection]);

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
  const firstInteractiveKey = useMemo(() => {
    if (state.status !== 'loaded') return null;
    for (let i = 0; i < lines.length; i++) {
      const line = i + 1;
      for (let j = 0; j < lines[i].length; j++) {
        const seg = lines[i][j];
        const hover = seg.hoverId != null ? state.document.hovers?.[seg.hoverId] : undefined;
        if (seg.text.trim().length > 0 && (hover !== undefined || seg.tacticId != null)) {
          return `${line}:${j}`;
        }
      }
    }
    return null;
  }, [state, lines]);
  const rovingTabKey = activeTokenKey ?? firstInteractiveKey;
  const title = theorem ?? module.split('.').at(-1) ?? 'Lean source';
  const path = state.status === 'loaded' ? state.document.path : module.replaceAll('.', '/') + '.lean';

  const inspectSegment = (line: number, tokenKey: string, segment: LeanSourceSegment) => {
    if (state.status !== 'loaded') return;
    const hover = segment.hoverId != null ? state.document.hovers?.[segment.hoverId] : undefined;
    const tacticId = segment.tacticId != null ? segment.tacticId : undefined;
    if (!hover && tacticId === undefined) return;
    setActiveTokenKey(tokenKey);
    setInspection({
      line,
      label: segment.text.trim() || `Line ${line}`,
      hover,
      tacticId,
    });
  };

  const moveFocus = (current: HTMLElement, direction: 'prev' | 'next' | 'first' | 'last') => {
    const list = listRef.current;
    if (!list) return;
    const tokens = Array.from(list.querySelectorAll<HTMLElement>('[data-token-key]'));
    if (tokens.length === 0) return;
    const idx = tokens.indexOf(current);
    let nextIdx = idx;
    if (direction === 'first') nextIdx = 0;
    else if (direction === 'last') nextIdx = tokens.length - 1;
    else if (direction === 'next') nextIdx = idx < 0 ? 0 : Math.min(tokens.length - 1, idx + 1);
    else nextIdx = idx < 0 ? 0 : Math.max(0, idx - 1);
    const target = tokens[nextIdx];
    const nextKey = target?.dataset.tokenKey;
    if (target && nextKey) {
      setActiveTokenKey(nextKey);
      target.focus();
    }
  };

  const publishedModuleTarget = inspection?.hover?.kind === 'module' && inspection.hover.name
    ? LEAN_SOURCE_MODULES.find((entry) => entry.name === inspection.hover?.name)
    : undefined;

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
        {inspection && (
          <div className="sticky top-3 z-30 h-0 overflow-visible">
            <section
              aria-label="Lean token inspector"
              aria-live="polite"
              className="max-h-[40vh] overflow-y-auto rounded-md border border-border bg-card/95 p-4 text-sm shadow-lg backdrop-blur-sm"
            >
              <div className="flex items-start justify-between gap-4">
                <div className="min-w-0 flex-1 space-y-2">
                  <div className="flex flex-wrap items-baseline gap-2">
                    <span className="font-mono text-xs text-muted-foreground">Line {inspection.line}</span>
                    <code className="font-mono font-medium text-foreground">{inspection.hover?.name ?? inspection.label}</code>
                    {publishedModuleTarget && (
                      <Link
                        href={`/source/${encodeURIComponent(publishedModuleTarget.name)}?returnTo=${encodeURIComponent(returnTo)}`}
                        className="text-xs font-medium text-primary underline underline-offset-4"
                      >
                        Open module
                      </Link>
                    )}
                  </div>
                  {inspection.hover?.signature && (
                    <pre className="overflow-x-auto rounded bg-muted/60 px-2.5 py-1.5 font-mono text-xs text-foreground">
                      {inspection.hover.signature}
                    </pre>
                  )}
                  {inspection.hover?.docs && (
                    <p className="whitespace-pre-wrap text-xs leading-relaxed text-muted-foreground">
                      {inspection.hover.docs}
                    </p>
                  )}
                  {inspection.tacticId !== undefined && (
                    <div className="space-y-2 border-t border-border pt-2">
                      <p className="text-xs font-medium text-muted-foreground">Proof state</p>
                      {tacticState.status === 'loading' && (
                        <p className="font-mono text-xs text-muted-foreground">Loading proof state…</p>
                      )}
                      {tacticState.status === 'error' && (
                        <p role="alert" className="text-xs text-destructive">{tacticState.message}</p>
                      )}
                      {tacticState.status === 'loaded' && (
                        tacticState.tactic.goals.length === 0 ? (
                          <p className="font-mono text-xs text-muted-foreground">No goals</p>
                        ) : (
                          tacticState.tactic.goals.map((goal, goalIndex) => (
                            <div key={goalIndex} className="rounded bg-muted/60 px-2.5 py-2 font-mono text-xs">
                              {goal.name && <div className="mb-1 text-muted-foreground">case {goal.name}</div>}
                              {goal.hypotheses.map((hyp, hypIndex) => (
                                <div key={hypIndex} className="text-muted-foreground">
                                  {hyp.names.join(' ')} : {hyp.type}
                                </div>
                              ))}
                              <div className="mt-1 text-foreground">
                                {goal.goalPrefix}{goal.conclusion}
                              </div>
                            </div>
                          ))
                        )
                      )}
                    </div>
                  )}
                </div>
                <button
                  type="button"
                  aria-label="Close inspector"
                  onClick={() => setInspection(null)}
                  className="inline-flex h-7 w-7 shrink-0 items-center justify-center rounded border border-border text-muted-foreground hover:bg-accent hover:text-foreground"
                >
                  <X aria-hidden="true" className="h-3.5 w-3.5" />
                </button>
              </div>
            </section>
          </div>
        )}
        {state.status === 'loaded' && (
          <ol ref={listRef} aria-label={`Lean source for ${path}`} className="lean-source">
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
                    {segments.map((segment, partIndex) => {
                      const hover = segment.hoverId != null ? state.document.hovers?.[segment.hoverId] : undefined;
                      const interactive = segment.text.trim().length > 0
                        && (hover !== undefined || segment.tacticId != null);
                      const tokenKey = `${line}:${partIndex}`;
                      const baseClass = segment.className ? `lean-token lean-token-${segment.className}` : '';
                      const interactiveClass = interactive ? 'lean-token-interactive' : '';
                      const className = [baseClass, interactiveClass].filter(Boolean).join(' ') || undefined;
                      return (
                        <span
                          key={`${partIndex}-${segment.text}`}
                          data-token-key={interactive ? tokenKey : undefined}
                          className={className}
                          title={hover ? formatHoverTitle(hover) : undefined}
                          role={interactive ? 'button' : undefined}
                          tabIndex={interactive ? (tokenKey === rovingTabKey ? 0 : -1) : undefined}
                          onFocus={interactive ? () => setActiveTokenKey(tokenKey) : undefined}
                          onClick={interactive ? () => inspectSegment(line, tokenKey, segment) : undefined}
                          onKeyDown={interactive ? (event) => {
                            if (event.key === 'Enter' || event.key === ' ') {
                              event.preventDefault();
                              inspectSegment(line, tokenKey, segment);
                            } else if (event.key === 'ArrowRight' || event.key === 'ArrowDown') {
                              event.preventDefault();
                              moveFocus(event.currentTarget, 'next');
                            } else if (event.key === 'ArrowLeft' || event.key === 'ArrowUp') {
                              event.preventDefault();
                              moveFocus(event.currentTarget, 'prev');
                            } else if (event.key === 'Home') {
                              event.preventDefault();
                              moveFocus(event.currentTarget, 'first');
                            } else if (event.key === 'End') {
                              event.preventDefault();
                              moveFocus(event.currentTarget, 'last');
                            }
                          } : undefined}
                        >
                          {segment.text}
                        </span>
                      );
                    })}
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
