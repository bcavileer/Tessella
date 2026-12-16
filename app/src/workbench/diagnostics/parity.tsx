import { useState } from 'react';
import { Button } from '@/ui/button';
import { ParityReport, runParity } from '@/tilings/draw/gpu/diagnostics/parity';

export function GpuParity() {
  const [running, setRunning] = useState(false);
  const [status, setStatus] = useState('Ready');
  const [report, setReport] = useState<ParityReport | null>(null);

  const run = async () => {
    if (running) return;
    setRunning(true);
    setReport(null);
    try {
      setReport(await runParity(setStatus));
      setStatus('Complete');
    } catch (error) {
      setStatus(error instanceof Error ? error.message : String(error));
    } finally {
      setRunning(false);
    }
  };

  const copy = async () => {
    if (!report) return;
    await navigator.clipboard.writeText(JSON.stringify(report, null, 2));
    setStatus('Results copied');
  };

  const environment = report?.environment;
  return (
    <div className="fixed inset-0 z-[100] overflow-auto bg-slate-950/95 p-4 text-slate-100 sm:p-8">
      <div className="mx-auto max-w-5xl">
        <div className="flex flex-wrap items-center justify-between gap-3">
          <div>
            <p className="text-xs font-semibold uppercase tracking-[0.2em] text-cyan-400">Diagnostics</p>
            <h1 className="mt-1 text-2xl font-semibold">Renderer parity check</h1>
            <p className="mt-1 text-sm text-slate-400">
              Draws the same scenes with Canvas, WebGL2 and WebGPU (grid on) and compares the pixels with Canvas.
            </p>
          </div>
          <div className="flex gap-2">
            <Button onClick={run} disabled={running} className="bg-cyan-500 text-slate-950 hover:bg-cyan-400">
              {running ? 'Running…' : 'Run check'}
            </Button>
            <Button variant="outline" onClick={copy} disabled={!report}>Copy JSON</Button>
          </div>
        </div>
        <p role="status" className="mt-5 rounded border border-slate-700 bg-slate-900 px-3 py-2 font-mono text-sm text-cyan-200">
          {status}
        </p>
        {environment && (
          <div className="mt-3 grid gap-1 rounded border border-slate-800 bg-slate-900 px-3 py-2 text-xs text-slate-300 sm:grid-cols-2">
            <span>WebGPU: {environment.webgpuDescription || environment.webgpuArchitecture || environment.webgpuVendor || 'unavailable'}</span>
            <span>Adapter: {environment.webgpuFallbackAdapter ? 'software fallback' : 'hardware'}</span>
            <span className="sm:col-span-2">WebGL2: {environment.webgl2Renderer || 'unavailable'}</span>
          </div>
        )}
        {report && (
          <div className="mt-5 overflow-x-auto rounded border border-slate-800">
            <table className="w-full text-left text-sm">
              <thead className="bg-slate-900 text-xs uppercase tracking-wide text-slate-400">
                <tr>
                  <th className="px-3 py-2">Tiling</th>
                  <th className="px-3 py-2">Scale</th>
                  <th className="px-3 py-2">Renderer</th>
                  <th className="px-3 py-2 text-right">Mean error</th>
                  <th className="px-3 py-2 text-right">Pixels differing</th>
                  <th className="px-3 py-2 text-right">Grid weight vs Canvas</th>
                  <th className="px-3 py-2">Result</th>
                </tr>
              </thead>
              <tbody>
                {report.rows.map((row) => (
                  <tr key={`${row.tiling}-${row.ratio}-${row.renderer}`} className="border-t border-slate-800">
                    <td className="px-3 py-2">{row.tiling}</td>
                    <td className="px-3 py-2">{row.ratio}×</td>
                    <td className="px-3 py-2">{row.renderer}</td>
                    <td className="px-3 py-2 text-right font-mono">{row.meanError?.toFixed(2) ?? '—'}</td>
                    <td className="px-3 py-2 text-right font-mono">
                      {row.mismatch === null ? '—' : `${(row.mismatch * 100).toFixed(1)}%`}
                    </td>
                    <td className="px-3 py-2 text-right font-mono">
                      {row.gridCoverage === null ? '—' : `${(row.gridCoverage * 100).toFixed(0)}%`}
                    </td>
                    <td className="px-3 py-2 text-amber-300">{row.error ?? 'OK'}</td>
                  </tr>
                ))}
              </tbody>
            </table>
          </div>
        )}
      </div>
    </div>
  );
}
