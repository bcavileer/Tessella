import { useEffect, useState } from 'react';
import { Button } from '@/components/ui/button';
import {
  Dialog,
  DialogContent,
  DialogDescription,
  DialogHeader,
  DialogTitle,
  DialogTrigger,
} from '@/components/ui/dialog';
import { inspectTiling, TilingInspection } from '@/lib/tilings/inspection';
import { TilingState } from '@/types/tiling';

function formatNumber(value: number): string {
  return value.toLocaleString();
}

export function TilingInspector({ tilingState }: { tilingState: TilingState }) {
  const [open, setOpen] = useState(false);
  const [report, setReport] = useState<TilingInspection | null>(null);
  const [error, setError] = useState<string | null>(null);
  const [copyError, setCopyError] = useState<string | null>(null);
  const [copyStatus, setCopyStatus] = useState<string | null>(null);

  useEffect(() => {
    if (!open) return;
    setError(null);
    setCopyError(null);
    setCopyStatus(null);
    setReport(null);
    let current = true;
    void (async () => {
      try {
        const { tileSize, currentTiling, patternParams } = tilingState;
        const next = await inspectTiling(
          currentTiling,
          {
            minX: -tileSize * 4,
            minY: -tileSize * 3,
            maxX: tileSize * 4,
            maxY: tileSize * 3,
          },
          tileSize,
          patternParams,
          128
        );
        if (current) setReport(next);
      } catch (cause) {
        if (current) setError(cause instanceof Error ? cause.message : 'Geometry inspection failed.');
      }
    })();
    return () => { current = false; };
  }, [open, tilingState.currentTiling, tilingState.patternParams, tilingState.tileSize]);

  const copyReport = async () => {
    if (!report) return;
    setCopyError(null);
    setCopyStatus(null);
    try {
      if (!navigator.clipboard?.writeText) throw new Error('Clipboard access is unavailable.');
      await navigator.clipboard.writeText(JSON.stringify(report, null, 2));
      setCopyStatus('JSON report copied.');
    } catch (cause) {
      setCopyError(cause instanceof Error ? cause.message : 'Could not copy the report.');
    }
  };

  return (
    <Dialog open={open} onOpenChange={setOpen}>
      <DialogTrigger asChild>
        <Button variant="outline" size="sm" aria-label="Inspect geometry">
          Inspect
        </Button>
      </DialogTrigger>
      <DialogContent className="max-h-[90vh] overflow-y-auto">
        <DialogHeader>
          <DialogTitle>Geometry inspection</DialogTitle>
          <DialogDescription>
            A deterministic sample patch around the origin. These diagnostics can find issues,
            but a clean report does not prove an infinite tiling is valid.
          </DialogDescription>
        </DialogHeader>
        {error && <p role="alert" className="text-sm text-destructive">{error}</p>}
        {!report && !error && <p role="status" className="text-sm text-gray-600">Inspecting geometry…</p>}
        {report && (
          <div className="space-y-4 text-sm">
            <div>
              <h3 className="font-semibold text-gray-900">
                {report.tiling.name} · {report.tiling.notation}
              </h3>
              <p className="text-gray-600">
                Backend: {report.diagnostics.backend.id}
                {report.diagnostics.backend.fallbackReason &&
                  ` (fallback: ${report.diagnostics.backend.fallbackReason})`}
              </p>
              <p className="text-gray-600">
                {formatNumber(report.summary.tileCount)} tiles in an 8 × 6 tile-size sample patch
              </p>
            </div>
            <dl className="grid grid-cols-2 gap-3">
              <div><dt className="text-gray-500">Vertices</dt><dd>{formatNumber(report.summary.vertexCount)}</dd></div>
              <div><dt className="text-gray-500">Interior vertices</dt><dd>{formatNumber(report.summary.interiorVertexCount)}</dd></div>
              <div><dt className="text-gray-500">Shared edges</dt><dd>{formatNumber(report.summary.sharedEdgeCount)}</dd></div>
              <div><dt className="text-gray-500">Boundary edges</dt><dd>{formatNumber(report.summary.boundaryEdgeCount)}</dd></div>
              <div><dt className="text-gray-500">Degenerate faces</dt><dd>{formatNumber(report.summary.degenerateTileCount)}</dd></div>
              <div><dt className="text-gray-500">Unmatched interior edges</dt><dd>{formatNumber(report.summary.unmatchedInteriorEdgeCount)}</dd></div>
              <div><dt className="text-gray-500">Angle-sum failures</dt><dd>{formatNumber(report.summary.angleSumFailureCount)}</dd></div>
            </dl>
            <section>
              <h3 className="font-semibold text-gray-900">Vertex configurations (polygon sides)</h3>
              {report.summary.vertexConfigurations.length ? (
                <ul className="mt-1 space-y-1">
                  {report.summary.vertexConfigurations.slice(0, 8).map(({ configuration, count }) => (
                    <li key={configuration} className="font-mono">
                      {configuration} <span className="font-sans text-gray-500">({formatNumber(count)})</span>
                    </li>
                  ))}
                </ul>
              ) : <p className="mt-1 text-gray-600">No interior vertices in this sample.</p>}
            </section>
            <section aria-live="polite">
              <h3 className="font-semibold text-gray-900">
                {report.diagnostics.status === 'no-issues-detected'
                  ? 'No issues detected'
                  : report.diagnostics.status === 'issues-detected'
                    ? 'Issues detected'
                    : 'Inconclusive sample'}
              </h3>
              <p className="text-gray-600">
                {formatNumber(report.coverage.sampled)} points sampled;{' '}
                {formatNumber(report.coverage.gapSampleCount)} gap samples and{' '}
                {formatNumber(report.coverage.overlapSampleCount)} overlap samples.
              </p>
              {report.diagnostics.unmatchedInteriorEdges.length > 0 && (
                <p className="text-destructive">
                  {report.diagnostics.unmatchedInteriorEdges.length} unmatched-edge examples available in JSON.
                </p>
              )}
              {report.diagnostics.status === 'inconclusive' && (
                <p className="text-gray-600">
                  The patch was too small for enough interior checks; inspect a larger region.
                </p>
              )}
            </section>
            <div className="flex items-center gap-3">
              <Button type="button" variant="outline" size="sm" onClick={copyReport}>
                Copy JSON report
              </Button>
              {copyError && <p role="alert" className="text-xs text-destructive">{copyError}</p>}
              {copyStatus && <p role="status" className="text-xs text-gray-600">{copyStatus}</p>}
            </div>
            <details>
              <summary className="cursor-pointer font-medium">Limitations</summary>
              <ul className="mt-2 list-disc space-y-1 pl-5 text-gray-600">
                {report.limitations.map((limitation) => <li key={limitation}>{limitation}</li>)}
              </ul>
            </details>
          </div>
        )}
      </DialogContent>
    </Dialog>
  );
}
