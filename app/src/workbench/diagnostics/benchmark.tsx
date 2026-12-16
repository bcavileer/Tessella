import { useState } from 'react';
import { BenchmarkComputeRun, BenchmarkResult, BENCHMARK_SCENES, BenchmarkRun, measureRefreshRate, queryGpuEnvironment, runCanvasBenchmark, runGpuBenchmark, runPenroseComputeBenchmark } from '@/tilings/draw/gpu/diagnostics/benchmark';
import { Button } from '@/ui/button';
import { GpuEnvironment } from '@/tilings/draw/gpu/types';

const WIDTH = 1280;
const HEIGHT = 720;

async function saveResult(result: BenchmarkResult): Promise<string | null> {
  const response = await fetch('/__tessella_bench', {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify(result),
  });
  if (!response.ok) return null;
  const body = await response.json() as { path?: string };
  return body.path ?? null;
}

function displayNumber(value: number, digits = 1): string {
  return Number.isFinite(value) ? value.toFixed(digits) : '—';
}

export function GpuBenchmark() {
  const [running, setRunning] = useState(false);
  const [status, setStatus] = useState('Ready');
  const [runs, setRuns] = useState<BenchmarkRun[]>([]);
  const [result, setResult] = useState<BenchmarkResult | null>(null);
  const [savedPath, setSavedPath] = useState<string | null>(null);
  const [graphics, setGraphics] = useState<Partial<GpuEnvironment>>({});
  const [computeRuns, setComputeRuns] = useState<BenchmarkComputeRun[]>([]);

  const run = async () => {
    if (running) return;
    setRunning(true);
    setRuns([]);
    setResult(null);
    setSavedPath(null);
    setGraphics({});
    setComputeRuns([]);
    const startedAt = new Date().toISOString();
    const completed: BenchmarkRun[] = [];
    const environments: BenchmarkResult['graphics'] = {};
    const references = new Map<string, Uint8ClampedArray | null>();
    const canvas = document.createElement('canvas');
    canvas.width = WIDTH;
    canvas.height = HEIGHT;

    try {
      for (const scene of BENCHMARK_SCENES) {
        setStatus(`${scene.name} — Canvas`);
        const diagnostics: string[] = [];
        try {
          const sample = await runCanvasBenchmark(canvas, scene, diagnostics);
          completed.push(sample.run);
          references.set(scene.id, sample.pixels);
        } catch (error) {
          diagnostics.push(error instanceof Error ? error.message : String(error));
          completed.push({
            schema: 1,
            scene: scene.id,
            renderer: 'canvas',
            tileCount: 0,
            generationMs: 0,
            uploadMs: 0,
            uncapped: { samples: 0, jsMsP50: 0, jsMsP95: 0, frameMsP50: 0, frameMsP95: 0, frameMsP99: 0, fps: 0 },
            paced30: { samples: 0, jsMsP50: 0, jsMsP95: 0, frameMsP50: 0, frameMsP95: 0, frameMsP99: 0, fps: 0 },
            pixelMismatch: null,
            pixelMeanAbsoluteError: null,
            pixelMismatchTolerance4: null,
            diagnostics,
          });
        }
        setRuns([...completed]);
        for (const renderer of ['webgl2', 'webgpu'] as const) {
          setStatus(`${scene.name} — ${renderer}`);
          const gpuCanvas = document.createElement('canvas');
          gpuCanvas.width = WIDTH;
          gpuCanvas.height = HEIGHT;
          const gpuDiagnostics: string[] = [];
          try {
            const sample = await runGpuBenchmark(
              gpuCanvas,
              scene,
              renderer,
              references.get(scene.id) ?? null,
              gpuDiagnostics,
            );
            completed.push(sample.run);
            Object.assign(environments, sample.environment);
          } catch (error) {
            gpuDiagnostics.push(error instanceof Error ? error.message : String(error));
            completed.push({
              schema: 1,
              scene: scene.id,
              renderer,
              tileCount: 0,
              generationMs: 0,
              uploadMs: 0,
              uncapped: { samples: 0, jsMsP50: 0, jsMsP95: 0, frameMsP50: 0, frameMsP95: 0, frameMsP99: 0, fps: 0 },
              paced30: { samples: 0, jsMsP50: 0, jsMsP95: 0, frameMsP50: 0, frameMsP95: 0, frameMsP99: 0, fps: 0 },
              pixelMismatch: null,
              pixelMeanAbsoluteError: null,
              pixelMismatchTolerance4: null,
              diagnostics: gpuDiagnostics,
            });
          }
          setRuns([...completed]);
        }
      }

      const activeGraphics = { ...await queryGpuEnvironment(), ...environments };
      const computeCanvas = document.createElement('canvas');
      computeCanvas.width = WIDTH;
      computeCanvas.height = HEIGHT;
      const completedCompute: BenchmarkComputeRun[] = [];
      const denseP3 = BENCHMARK_SCENES.find((scene) => scene.id === 'penrose-p3-dense')!;
      for (const variant of ['P3', 'P2'] as const) {
        setStatus(`Penrose ${variant} — WebGPU compute`);
        completedCompute.push(await runPenroseComputeBenchmark(computeCanvas, denseP3, variant));
        setComputeRuns([...completedCompute]);
      }
      const nextResult: BenchmarkResult = {
        schema: 2,
        benchmarkVersion: 'compute-instrumented-2',
        startedAt,
        finishedAt: new Date().toISOString(),
        userAgent: navigator.userAgent,
        dpr: window.devicePixelRatio,
        width: WIDTH,
        height: HEIGHT,
        measuredRefreshHz: await measureRefreshRate(),
        graphics: activeGraphics,
        runs: completed,
        computeRuns: completedCompute,
      };
      setResult(nextResult);
      setGraphics(activeGraphics);
      setSavedPath(await saveResult(nextResult));
      setStatus('Complete');
    } catch (error) {
      setStatus(error instanceof Error ? error.message : String(error));
    } finally {
      setRunning(false);
    }
  };

  const copy = async () => {
    if (!result) return;
    await navigator.clipboard.writeText(JSON.stringify(result, null, 2));
    setStatus('Results copied');
  };

  const download = () => {
    if (!result) return;
    const link = document.createElement('a');
    link.download = `tessella-benchmark-${result.startedAt.replace(/[:.]/g, '-')}.json`;
    link.href = URL.createObjectURL(new Blob([JSON.stringify(result, null, 2)], { type: 'application/json' }));
    link.click();
    URL.revokeObjectURL(link.href);
  };

  return (
    <div className="fixed inset-0 z-[100] overflow-auto bg-slate-950/95 p-4 text-slate-100 sm:p-8">
      <div className="mx-auto max-w-6xl">
        <div className="flex flex-wrap items-center justify-between gap-3">
          <div>
            <p className="text-xs font-semibold uppercase tracking-[0.2em] text-cyan-400">Experimental</p>
            <h1 className="mt-1 text-2xl font-semibold">Tessella rendering benchmark</h1>
            <p className="mt-1 text-sm text-slate-400">
              Fixed 1280×720 workload. Canvas, WebGL2 and WebGPU run the same scenes. Pixel checks disable grid lines to isolate fill geometry and color correctness from edge antialiasing.
            </p>
          </div>
          <div className="flex gap-2">
            <Button onClick={run} disabled={running} className="bg-cyan-500 text-slate-950 hover:bg-cyan-400">
              {running ? 'Running…' : 'Run benchmark'}
            </Button>
            <Button variant="outline" onClick={copy} disabled={!result}>Copy JSON</Button>
            <Button variant="outline" onClick={download} disabled={!result}>Download JSON</Button>
          </div>
          {!!computeRuns.length && (
            <div className="mt-5 overflow-x-auto rounded border border-slate-800">
              <div className="border-b border-slate-800 bg-slate-900 px-3 py-2 text-xs font-semibold uppercase tracking-wide text-cyan-300">
                Penrose compute generation
              </div>
              <table className="w-full text-left text-sm">
                <thead className="bg-slate-900 text-xs uppercase tracking-wide text-slate-400">
                  <tr>
                    <th className="px-3 py-2">Variant</th>
                    <th className="px-3 py-2 text-right">CPU half tiles</th>
                    <th className="px-3 py-2 text-right">GPU half tiles</th>
                    <th className="px-3 py-2 text-right">CPU p50/p95</th>
                    <th className="px-3 py-2 text-right">GPU cold</th>
                    <th className="px-3 py-2 text-right">GPU warm p50/p95</th>
                    <th className="px-3 py-2 text-right">Draw</th>
                    <th className="px-3 py-2 text-right">Steps</th>
                    <th className="px-3 py-2">Result</th>
                  </tr>
                </thead>
                <tbody>
                  {computeRuns.map((row) => (
                    <tr key={row.variant} className="border-t border-slate-800">
                      <td className="px-3 py-2">{row.variant}</td>
                      <td className="px-3 py-2 text-right font-mono">{row.cpuHalfTiles.toLocaleString()}</td>
                      <td className="px-3 py-2 text-right font-mono">{row.gpuHalfTiles.toLocaleString()}</td>
                      <td className="px-3 py-2 text-right font-mono">
                        {displayNumber(row.cpuGenerationMsP50)} / {displayNumber(row.cpuGenerationMsP95)} ms
                      </td>
                      <td className="px-3 py-2 text-right font-mono">
                        {displayNumber(row.gpuColdComputeMs)} ms
                      </td>
                      <td className="px-3 py-2 text-right font-mono">
                        {displayNumber(row.gpuWarmComputeMsP50)} / {displayNumber(row.gpuWarmComputeMsP95)} ms
                      </td>
                      <td className="px-3 py-2 text-right font-mono">
                        {displayNumber(row.gpuDrawCompletionMs)} ms
                      </td>
                      <td className="px-3 py-2 text-right font-mono">{row.steps}</td>
                      <td className="px-3 py-2 text-amber-300">{row.diagnostics.join('; ') || 'OK'}</td>
                    </tr>
                  ))}
                </tbody>
              </table>
            </div>
          )}
        </div>

        <p role="status" className="mt-5 rounded border border-slate-700 bg-slate-900 px-3 py-2 font-mono text-sm text-cyan-200">
          {status}
        </p>
        {savedPath && <p className="mt-2 text-sm text-emerald-300">Saved to {savedPath}</p>}
        {!!Object.keys(graphics).length && (
          <div className="mt-3 grid gap-1 rounded border border-slate-800 bg-slate-900 px-3 py-2 text-xs text-slate-300 sm:grid-cols-2">
            <span>WebGPU: {graphics.webgpuDescription || graphics.webgpuArchitecture || graphics.webgpuVendor || 'unavailable'}</span>
            <span>Adapter: {graphics.webgpuFallbackAdapter ? 'software fallback' : 'hardware'}</span>
            <span className="sm:col-span-2">WebGL2: {graphics.webgl2Renderer || 'unavailable'}</span>
          </div>
        )}

        <div className="mt-5 overflow-x-auto rounded border border-slate-800">
          <table className="w-full border-collapse text-left text-sm">
            <thead className="bg-slate-900 text-xs uppercase tracking-wide text-slate-400">
              <tr>
                <th className="px-3 py-2">Scene</th>
                <th className="px-3 py-2">Renderer</th>
                <th className="px-3 py-2 text-right">Tiles</th>
                <th className="px-3 py-2 text-right">Generate</th>
                <th className="px-3 py-2 text-right">JS p95</th>
                <th className="px-3 py-2 text-right">Frame p95</th>
                <th className="px-3 py-2 text-right">FPS</th>
                <th className="px-3 py-2 text-right">Pixel diff &gt;4</th>
                <th className="px-3 py-2">Result</th>
              </tr>
            </thead>
            <tbody>
              {runs.map((row) => (
                <tr key={`${row.scene}-${row.renderer}`} className="border-t border-slate-800">
                  <td className="px-3 py-2">{BENCHMARK_SCENES.find((scene) => scene.id === row.scene)?.name ?? row.scene}</td>
                  <td className="px-3 py-2">{row.renderer}</td>
                  <td className="px-3 py-2 text-right font-mono">{row.tileCount.toLocaleString()}</td>
                  <td className="px-3 py-2 text-right font-mono">{displayNumber(row.generationMs)} ms</td>
                  <td className="px-3 py-2 text-right font-mono">{displayNumber(row.uncapped.jsMsP95)} ms</td>
                  <td className="px-3 py-2 text-right font-mono">{displayNumber(row.uncapped.frameMsP95)} ms</td>
                  <td className="px-3 py-2 text-right font-mono">{displayNumber(row.uncapped.fps)}</td>
                  <td className="px-3 py-2 text-right font-mono">
                    {row.pixelMismatchTolerance4 === null
                      ? '—'
                      : `${displayNumber(row.pixelMismatchTolerance4 * 100, 2)}%`}
                  </td>
                  <td className="px-3 py-2 text-amber-300">{row.diagnostics.join('; ') || 'OK'}</td>
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      </div>
    </div>
  );
}
