import { useEffect, useRef, useState } from 'react';
import { createOrbitCamera } from '@/gpu/orbit-camera';
import { createFourDCameraController } from '@/gpu/rotation-4d';
import { createSimplicialRenderer, type SimplicialRenderer } from '@/gpu/simplicial-renderer';
import { createSimplicialSlicer, type SliceCounts } from '@/gpu/slice-4d';
import { initializeNativeCore } from '@/lean/core';
import { Button } from '@/ui/button';
import { decodeCell600Data, type Cell600Data } from './cell600-data';
import { cell600ExactSliceSigns, cell600SnapDirections, type Cell600SnapDirection } from './cell600-snap-directions';

type Camera4D = ReturnType<typeof createFourDCameraController>;
type OrbitCamera = ReturnType<typeof createOrbitCamera>;

interface SectionModel {
  data: Cell600Data;
  directions: Cell600SnapDirection[];
  camera4D: Camera4D;
  orbit: OrbitCamera;
  slice: ReturnType<typeof createSimplicialSlicer>;
  renderer: SimplicialRenderer;
}

export default function Cell600Sections() {
  const canvasRef = useRef<HTMLCanvasElement>(null);
  const modelRef = useRef<SectionModel | null>(null);
  const drawRef = useRef<(() => void) | null>(null);
  const dragRef = useRef<{ x: number; y: number; orbit: boolean } | null>(null);
  const [status, setStatus] = useState('Loading 600-cell data...');
  const [backend, setBackend] = useState('');
  const [failure, setFailure] = useState<string | null>(null);
  const [selected, setSelected] = useState<string | null>(null);
  const [counts, setCounts] = useState<SliceCounts | null>(null);

  useEffect(() => {
    const canvas = canvasRef.current;
    if (!canvas) return;
    let active = true;
    let resizeFrame = 0;
    const observer = new ResizeObserver(() => {
      if (resizeFrame) cancelAnimationFrame(resizeFrame);
      resizeFrame = requestAnimationFrame(() => drawRef.current?.());
    });
    const handleWheel = (event: WheelEvent) => {
      event.preventDefault();
      const model = modelRef.current;
      if (!model) return;
      model.orbit.dolly(Math.exp(event.deltaY * 0.001));
      drawRef.current?.();
    };
    observer.observe(canvas);
    canvas.addEventListener('wheel', handleWheel, { passive: false });

    void (async () => {
      try {
        const core = await initializeNativeCore();
        if (!active) return;
        const data = decodeCell600Data(core.cell600());
        const directions = cell600SnapDirections(data);
        const camera4D = createFourDCameraController(directions);
        const orbit = createOrbitCamera({ distance: 3.1 });
        const renderer = await createSimplicialRenderer(canvas, message => {
          if (active) setFailure(message);
        });
        if (!active) {
          renderer.destroy();
          return;
        }
        const model: SectionModel = {
          data,
          directions,
          camera4D,
          orbit,
          slice: createSimplicialSlicer(data),
          renderer,
        };
        modelRef.current = model;
        setBackend(renderer.backend === 'webgpu'
          ? 'WebGPU'
          : `WebGL2 fallback: ${renderer.fallbackReason ?? 'WebGPU is unavailable.'}`);
        drawRef.current = () => {
          const currentCanvas = canvasRef.current;
          if (!currentCanvas || !modelRef.current) return;
          const current = modelRef.current;
          const camera = current.camera4D.snapshot();
          const target = current.directions.find(direction => direction.id === camera.snappedDirection);
          const geometry = current.slice(
            camera.rotation,
            0,
            target ? cell600ExactSliceSigns(current.data, target) : undefined,
          );
          const bounds = currentCanvas.getBoundingClientRect();
          current.renderer.draw(
            geometry,
            current.orbit.viewProjection(Math.max(0.01, bounds.width / Math.max(1, bounds.height))),
          );
          setSelected(target?.id ?? null);
          setCounts(target ? geometry.counts : null);
          if (target) {
            setStatus(
              `${target.label} · V ${geometry.counts.vertices} · E ${geometry.counts.edges} · ` +
              `F ${geometry.counts.faces} · V − E + F = ${geometry.counts.euler}`,
            );
          } else {
            setStatus('Continuous section · exact counts are shown at a snap.');
          }
        };
        drawRef.current();
      } catch (cause) {
        if (active) {
          setStatus('');
          setFailure(cause instanceof Error ? cause.message : String(cause));
        }
      }
    })();

    return () => {
      active = false;
      observer.disconnect();
      canvas.removeEventListener('wheel', handleWheel);
      if (resizeFrame) cancelAnimationFrame(resizeFrame);
      modelRef.current?.renderer.destroy();
      modelRef.current = null;
      drawRef.current = null;
    };
  }, []);

  const chooseDirection = (id: string) => {
    const model = modelRef.current;
    if (!model) return;
    model.camera4D.selectSnap(id);
    drawRef.current?.();
  };

  const reset = () => {
    const model = modelRef.current;
    if (!model) return;
    model.camera4D.reset();
    model.orbit.reset();
    drawRef.current?.();
  };

  return (
    <main className="flex min-h-0 flex-1 flex-col gap-3 p-4">
      <h1 className="font-display text-2xl">600-cell sections</h1>
      <p className="max-w-prose text-sm leading-relaxed">
        A central hyperplane cuts the four-dimensional 600-cell into a three-dimensional polyhedron.
        Drag to turn the slice; hold Shift while dragging to orbit the view. Choose a vertex, edge,
        triangular-face, or tetrahedral-cell direction to snap exactly. Combinatorial counts appear
        only at those exact orientations.
      </p>
      <div className="flex flex-wrap items-center gap-2">
        <Button
          variant={selected === 'vertex' ? 'default' : 'outline'}
          aria-pressed={selected === 'vertex'}
          onClick={() => chooseDirection('vertex')}
        >
          Vertex
        </Button>
        <Button
          variant={selected === 'edge' ? 'default' : 'outline'}
          aria-pressed={selected === 'edge'}
          onClick={() => chooseDirection('edge')}
        >
          Edge
        </Button>
        <Button
          variant={selected === 'face' ? 'default' : 'outline'}
          aria-pressed={selected === 'face'}
          onClick={() => chooseDirection('face')}
        >
          Face
        </Button>
        <Button
          variant={selected === 'cell' ? 'default' : 'outline'}
          aria-pressed={selected === 'cell'}
          onClick={() => chooseDirection('cell')}
        >
          Cell
        </Button>
        <Button variant="outline" onClick={reset}>Reset</Button>
        <span className="text-sm text-muted-foreground">{backend}</span>
      </div>
      <p role="status" aria-live="polite" className="min-h-5 text-sm text-muted-foreground">
        {status}
        {counts && counts.euler !== 2 && ' · Section topology check failed'}
      </p>
      {failure && <p role="alert" className="text-sm text-destructive">Section renderer error: {failure}</p>}
      <div className="relative min-h-[280px] w-full flex-1">
        <canvas
          ref={canvasRef}
          className="absolute inset-0 h-full w-full touch-none rounded border border-border focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          role="img"
          aria-label="Interactive three-dimensional hyperplane section of the 600-cell"
          tabIndex={0}
          onPointerDown={event => {
            if (event.button !== 0) return;
            event.currentTarget.setPointerCapture(event.pointerId);
            dragRef.current = { x: event.clientX, y: event.clientY, orbit: event.shiftKey };
          }}
          onPointerMove={event => {
            const previous = dragRef.current;
            const model = modelRef.current;
            if (!previous || !model) return;
            const deltaX = event.clientX - previous.x;
            const deltaY = event.clientY - previous.y;
            dragRef.current = { x: event.clientX, y: event.clientY, orbit: previous.orbit };
            if (previous.orbit || event.shiftKey) model.orbit.orbit(deltaX * 0.008, deltaY * 0.008);
            else model.camera4D.drag(deltaX, deltaY);
            drawRef.current?.();
          }}
          onPointerUp={() => { dragRef.current = null; }}
          onPointerCancel={() => { dragRef.current = null; }}
          onLostPointerCapture={() => { dragRef.current = null; }}
          onKeyDown={event => {
            const model = modelRef.current;
            if (!model) return;
            if (model.camera4D.handleKey(event.key, event.shiftKey)) {
              if (event.key === 'Escape') model.orbit.reset();
              event.preventDefault();
              drawRef.current?.();
            }
          }}
        />
      </div>
      <p className="text-xs text-muted-foreground">
        Arrow keys turn the slice; Q/E, A/D, Z/C, and R/F nudge the other rotation planes.
        Shift with an arrow makes a fine adjustment. Scroll to zoom.
      </p>
    </main>
  );
}
