import { useState } from 'react';
import { Link } from 'wouter';
import { ProofStatusBadge } from '@/components/book/proof-status-badge';
import { PageTitleBar, PublicationHeader } from '@/components/shell/publication-header';
import { getChapter, lensHref } from '@/lib/book/book-1';
import { BOOK_PATHS } from '@/lib/book/books';
import { getTiling, TILING_REGISTRY } from '@/lib/tilings';
import { getTilingProofScope } from '@/lib/tilings/tiling-proof-scope';
import { leanSourceHref, PROOF_SCOPE_ANCHOR } from '@/lib/lean-source';
import { readPermalink, writePermalink } from '@/lib/permalink';
import type { TilingState, TilingType } from '@/types/tiling';

export default function ProofScopePage() {
  const [tilingState, setTilingState] = useState<TilingState>(() => readPermalink(window.location.search).state);
  const params = new URLSearchParams(window.location.search);
  const rawFigureId = params.get('figure') ?? undefined;
  const requestedChapter = rawFigureId ? getChapter(rawFigureId) : undefined;
  const figureId = requestedChapter?.figure ? requestedChapter.id : undefined;
  const tiling = getTilingProofScope(tilingState.currentTiling, tilingState.patternParams);
  const entry = getTiling(tilingState.currentTiling);
  const tiers = [
    { title: 'Exact model', tier: tiling.exactModel },
    { title: 'Runtime correspondence', tier: tiling.runtimeCorrespondence },
    { title: 'Viewport verified', tier: tiling.viewportVerified },
  ];

  const selectTiling = (nextTiling: TilingType) => {
    const nextState = { ...tilingState, currentTiling: nextTiling };
    setTilingState(nextState);
    const url = writePermalink(new URL(window.location.href), nextState);
    window.history.replaceState(window.history.state, '', url);
  };

  return (
    <div className="min-h-screen bg-background text-foreground">
      <PublicationHeader book={1} lens="Proof Scope" state={tilingState} figureId={figureId} />
      <PageTitleBar
        title="What is proved?"
        subtitle="Exact proofs, runtime guarantees, and viewport coverage are shown separately."
      />
      <main className="mx-auto max-w-6xl px-5 py-8 sm:px-8">
        <div className="flex flex-wrap items-center gap-3">
          <label htmlFor="proof-tiling" className="text-sm font-medium">Tiling</label>
          <select
            id="proof-tiling"
            value={tilingState.currentTiling}
            onChange={(event) => selectTiling(event.target.value as TilingType)}
            className="min-h-11 min-w-64 rounded-md border border-input bg-card px-3 text-sm focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          >
            {TILING_REGISTRY.map((item) => (
              <option key={item.id} value={item.id}>{item.name}</option>
            ))}
          </select>
          {figureId && (
            <Link
              href={lensHref(BOOK_PATHS.book1.explore, tilingState, figureId)}
              className="text-sm text-primary underline underline-offset-4"
            >
              Open Figure {figureId} in Explore
            </Link>
          )}
        </div>

        <section id={PROOF_SCOPE_ANCHOR} className="mt-6 scroll-mt-32 rounded-lg border border-border bg-card p-5 shadow-sm sm:p-7">
          <p className="font-mono text-xs uppercase tracking-[0.14em] text-muted-foreground">{entry.category}</p>
          <h2 className="mt-1 font-display text-3xl">{entry.name}</h2>
          <div className="mt-6 space-y-4">
            {tiers.map(({ title, tier }) => (
              <article key={title} className="border-t border-border pt-4 first:border-0 first:pt-0">
                <div className="flex flex-wrap items-center justify-between gap-3">
                  <h3 className="text-lg font-semibold">{title}</h3>
                  <ProofStatusBadge status={tier.status} />
                </div>
                <p className="mt-2 leading-relaxed text-muted-foreground">{tier.summary}</p>
                {tier.evidence.length > 0 && (
                  <ul className="mt-3 space-y-1">
                    {tier.evidence.map((item) => (
                      <li key={item.label}>
                        <Link
                          className="text-sm text-primary underline underline-offset-4"
                          href={leanSourceHref(
                            item.path,
                            item.theorem,
                            `${BOOK_PATHS.book1.proof}${window.location.search}#${PROOF_SCOPE_ANCHOR}`,
                          )}
                        >
                          {item.label}
                        </Link>
                      </li>
                    ))}
                  </ul>
                )}
              </article>
            ))}
          </div>
          <div className="mt-6 border-t border-border pt-4">
            <h3 className="font-semibold">Limits</h3>
            <p className="mt-2 leading-relaxed text-muted-foreground">{tiling.limitations}</p>
          </div>
        </section>
      </main>
    </div>
  );
}
