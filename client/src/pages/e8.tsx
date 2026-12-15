import { useEffect, useRef, useState } from 'react';
import { BookPicker } from '@/components/shell/publication-header';
import { Button } from '@/components/ui/button';
import { initializeNativeCore } from '@/lib/native/lean-native';
import { decodeE8Graph } from '@/lib/e8/e8-graph';
import { createE8Renderer, type E8Renderer, type E8View } from '@/lib/e8/e8-renderer';

const initialView: E8View = { zoom: 1, panX: 0, panY: 0, showEdges: true };

export default function E8Explorer() {
  const canvasRef = useRef<HTMLCanvasElement>(null);
  const rendererRef = useRef<E8Renderer | null>(null);
  const viewRef = useRef<E8View>(initialView);
  const dragRef = useRef<{ x: number; y: number } | null>(null);
  const [view, setView] = useState(initialView);
  const [status, setStatus] = useState('Loading E8 graph...');
  const [error, setError] = useState<string | null>(null);

  const failRenderer = (message: string) => {
    const renderer = rendererRef.current;
    rendererRef.current = null;
    renderer?.destroy();
    setStatus('');
    setError(message);
  };

  const drawView = (nextView: E8View) => {
    const renderer = rendererRef.current;
    if (!renderer) return;
    try {
      renderer.draw(nextView);
    } catch (cause) {
      failRenderer(cause instanceof Error ? cause.message : String(cause));
    }
  };

  useEffect(() => {
    viewRef.current = view;
    drawView(view);
  }, [view]);

  useEffect(() => {
    const canvas = canvasRef.current;
    if (!canvas) return;
    let active = true;
    const resize = () => {
      const bounds = canvas.getBoundingClientRect();
      const dpr = window.devicePixelRatio || 1;
      const width = Math.max(1, Math.round(bounds.width * dpr));
      const height = Math.max(1, Math.round(bounds.height * dpr));
      if (canvas.width !== width) canvas.width = width;
      if (canvas.height !== height) canvas.height = height;
      drawView(viewRef.current);
    };
    const observer = new ResizeObserver(resize);
    observer.observe(canvas);
    window.addEventListener('resize', resize);
    const wheel = (event: WheelEvent) => {
      event.preventDefault();
      setView(current => ({
        ...current, zoom: Math.min(20, Math.max(0.1, current.zoom * Math.exp(-event.deltaY * 0.001))),
      }));
    };
    canvas.addEventListener('wheel', wheel, { passive: false });
    void (async () => {
      try {
        const core = await initializeNativeCore();
        const graph = decodeE8Graph(core.e8Graph());
        const renderer = await createE8Renderer(canvas, graph, message => {
          if (active) failRenderer(message);
        });
        if (!active) {
          renderer.destroy();
          return;
        }
        rendererRef.current = renderer;
        resize();
        if (rendererRef.current) setStatus('240 roots · 6,720 nearest-neighbor edges');
      } catch (cause) {
        if (active) {
          failRenderer(cause instanceof Error ? cause.message : String(cause));
        }
      }
    })();
    return () => {
      active = false;
      observer.disconnect();
      window.removeEventListener('resize', resize);
      canvas.removeEventListener('wheel', wheel);
      rendererRef.current?.destroy();
      rendererRef.current = null;
    };
  }, []);

  const zoomBy = (factor: number) => setView(current => ({
    ...current, zoom: Math.min(20, Math.max(0.1, current.zoom * factor)),
  }));
  return (
    <main className="flex h-screen min-h-[500px] flex-col gap-3 bg-background p-4 text-foreground">
      <header className="flex flex-wrap items-center gap-3">
        <h1 className="font-display text-2xl">E8 in a plane</h1>
        <div className="ml-auto"><BookPicker book={2} /></div>
      </header>
      <p className="max-w-prose text-sm leading-relaxed">
        The eight rings show 240 points from the E8 arrangement in eight-dimensional space,
        projected onto a plane. Each dot is one point; each line joins a pair that are nearest
        neighbours in eight dimensions.
      </p>
      <p className="max-w-prose text-sm leading-relaxed">
        This is a Coxeter-plane projection: a particular plane chosen so that a symmetry of
        E8 appears as a 12° turn. After 30 turns the points return to their starting positions,
        forming eight rings of 30 points. E8 has 696,729,600 symmetries, and the graph has
        6,720 nearest-neighbour edges.
      </p>
      <p className="text-sm text-muted-foreground">
        A projection of the finite E8 root shell, not a cut-and-project tiling.
        Drag or use arrow keys to pan; scroll or use + and - to zoom.
      </p>
      <div className="flex flex-wrap items-center gap-3">
        <Button variant="outline" onClick={() => zoomBy(1.2)}>Zoom in</Button>
        <Button variant="outline" onClick={() => zoomBy(1 / 1.2)}>Zoom out</Button>
        <Button variant="outline" onClick={() => setView(initialView)}>Reset</Button>
        <label className="flex items-center gap-2">
          <input type="checkbox" checked={view.showEdges} onChange={event =>
            setView(current => ({ ...current, showEdges: event.target.checked }))} />
          Show edges
        </label>
        <span role="status">{status}</span>
      </div>
      <details className="text-sm text-muted-foreground">
        <summary className="cursor-pointer">About the mathematics</summary>
        <p className="mt-2 max-w-prose">
          Lean checks the exact root and nearest-neighbour counts and properties of the E8
          lattice. The numerical projection and GPU drawing are tested separately.
        </p>
      </details>
      {error && <p role="alert" className="text-destructive">WebGPU explorer error: {error}</p>}
      <div className="relative min-h-[320px] w-full flex-1">
      <canvas
        ref={canvasRef}
        className="absolute inset-0 h-full w-full touch-none rounded border border-border"
        aria-label="Projection of E8 onto a plane"
        tabIndex={0}
        onPointerDown={event => {
          event.currentTarget.setPointerCapture(event.pointerId);
          dragRef.current = { x: event.clientX, y: event.clientY };
        }}
        onPointerMove={event => {
          const previous = dragRef.current;
          if (!previous) return;
          const dpr = window.devicePixelRatio || 1;
          const dx = (event.clientX - previous.x) * dpr;
          const dy = (event.clientY - previous.y) * dpr;
          dragRef.current = { x: event.clientX, y: event.clientY };
          setView(current => ({ ...current, panX: current.panX + dx, panY: current.panY + dy }));
        }}
        onPointerUp={() => { dragRef.current = null; }}
        onPointerCancel={() => { dragRef.current = null; }}
        onKeyDown={event => {
          if (event.key === '+' || event.key === '=') zoomBy(1.2);
          else if (event.key === '-') zoomBy(1 / 1.2);
          else if (event.key.startsWith('Arrow')) {
            const dpr = window.devicePixelRatio || 1;
            setView(current => ({
              ...current,
              panX: current.panX + (event.key === 'ArrowRight' ? 20 : event.key === 'ArrowLeft' ? -20 : 0) * dpr,
              panY: current.panY + (event.key === 'ArrowDown' ? 20 : event.key === 'ArrowUp' ? -20 : 0) * dpr,
            }));
          } else return;
          event.preventDefault();
        }}
      />
      </div>
    </main>
  );
}
