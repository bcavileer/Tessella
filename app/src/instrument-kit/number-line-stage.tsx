import { useCallback, useEffect, useRef, useState } from 'react';
import type { KeyboardEvent, PointerEvent } from 'react';
import { DraftingStage } from './drafting-stage';
import {
  InstrumentFrame,
  InstrumentHint,
  InstrumentReadout,
} from './instrument-chrome';
import {
  denominatorForScale,
  formatNumberLinePosition,
  rationalTarget,
  snapNumberLinePosition,
} from './number-line-model';
import type { NumberLinePosition, NumberLineTarget, RationalTarget } from './number-line-model';

const VIEW_WIDTH = 800;
const VIEW_HEIGHT = 180;
const AXIS_START = 28;
const AXIS_END = VIEW_WIDTH - AXIS_START;
const AXIS_Y = 102;
const MIN_SCALE = 160;
const MAX_SCALE = 960;
const MAX_ABS_POSITION = 1_000_000;
const CAPTURE_PIXELS = 14;

interface NumberLineView {
  center: number;
  pixelsPerUnit: number;
}

interface DragState {
  element: SVGSVGElement;
  pointerId: number;
  kind: 'position' | 'pan';
  startX: number;
  startCenter: number;
  pixelsPerUnit: number;
}

export function NumberLineStage({
  caption,
  ticks: suppliedTicks,
  targets,
  initialCenter = 1.5,
  initialPixelsPerUnit = 240,
}: {
  caption: string;
  /** Exact tick positions, supplied as data. The stage chooses which to draw; it never generates any. */
  ticks: readonly RationalTarget[];
  targets: readonly NumberLineTarget[];
  initialCenter?: number;
  initialPixelsPerUnit?: number;
}) {
  const [view, setView] = useState<NumberLineView>({
    center: initialCenter,
    pixelsPerUnit: initialPixelsPerUnit,
  });
  const [position, setPosition] = useState<NumberLinePosition>(() => rationalTarget(1, 1));
  const drag = useRef<DragState | null>(null);
  const svgRef = useRef<SVGSVGElement>(null);

  const denominator = denominatorForScale(view.pixelsPerUnit);
  const visibleMin = view.center - (AXIS_END - AXIS_START) / (2 * view.pixelsPerUnit);
  const visibleMax = view.center + (AXIS_END - AXIS_START) / (2 * view.pixelsPerUnit);
  const ticks = suppliedTicks
    .filter((tick) => tick.denominator <= denominator && tick.value >= visibleMin && tick.value <= visibleMax)
    .sort((left, right) => left.value - right.value);
  const snapTargets = [...ticks, ...targets];

  const xForValue = (value: number) =>
    VIEW_WIDTH / 2 + (value - view.center) * view.pixelsPerUnit;
  const localX = (element: SVGSVGElement, clientX: number) => {
    const bounds = element.getBoundingClientRect();
    return bounds.width > 0
      ? ((clientX - bounds.left) / bounds.width) * VIEW_WIDTH
      : clientX;
  };
  const setPositionFromValue = (
    value: number,
    availableTargets: readonly NumberLineTarget[] = snapTargets,
  ) => {
    setPosition(snapNumberLinePosition(
      Math.max(-MAX_ABS_POSITION, Math.min(MAX_ABS_POSITION, value)),
      availableTargets,
      view.pixelsPerUnit,
      CAPTURE_PIXELS,
    ).position);
  };

  const reset = () => {
    const activeDrag = drag.current;
    if (activeDrag?.element.hasPointerCapture(activeDrag.pointerId)) {
      activeDrag.element.releasePointerCapture(activeDrag.pointerId);
    }
    setView({ center: initialCenter, pixelsPerUnit: initialPixelsPerUnit });
    setPosition(rationalTarget(1, 1));
    drag.current = null;
  };

  const zoomAt = useCallback((x: number, factor: number) => {
    setView(current => {
      const pixelsPerUnit = Math.max(MIN_SCALE, Math.min(MAX_SCALE, current.pixelsPerUnit * factor));
      const valueAtPointer = current.center + (x - VIEW_WIDTH / 2) / current.pixelsPerUnit;
      return {
        pixelsPerUnit,
        center: Math.max(
          -MAX_ABS_POSITION,
          Math.min(MAX_ABS_POSITION, valueAtPointer - (x - VIEW_WIDTH / 2) / pixelsPerUnit),
        ),
      };
    });
  }, []);

  useEffect(() => {
    const svg = svgRef.current;
    if (!svg) return;
    const handleWheel = (event: WheelEvent) => {
      event.preventDefault();
      const bounds = svg.getBoundingClientRect();
      const x = bounds.width > 0
        ? ((event.clientX - bounds.left) / bounds.width) * VIEW_WIDTH
        : event.clientX;
      zoomAt(x, Math.exp(-event.deltaY * 0.001));
    };
    svg.addEventListener('wheel', handleWheel, { passive: false });
    return () => svg.removeEventListener('wheel', handleWheel);
  }, [zoomAt]);

  const pointerDown = (event: PointerEvent<SVGSVGElement>) => {
    if (event.button !== 0 || !event.isPrimary) return;
    const x = localX(event.currentTarget, event.clientX);
    drag.current = {
      element: event.currentTarget,
      pointerId: event.pointerId,
      kind: Math.abs(x - xForValue(position.value)) <= 20 ? 'position' : 'pan',
      startX: x,
      startCenter: view.center,
      pixelsPerUnit: view.pixelsPerUnit,
    };
    event.currentTarget.setPointerCapture(event.pointerId);
    event.currentTarget.querySelector<SVGGElement>('[role="slider"]')?.focus({ preventScroll: true });
  };

  const pointerMove = (event: PointerEvent<SVGSVGElement>) => {
    const activeDrag = drag.current;
    if (!activeDrag) return;
    const x = localX(event.currentTarget, event.clientX);
    if (activeDrag.kind === 'position') {
      const value = activeDrag.startCenter + (x - VIEW_WIDTH / 2) / activeDrag.pixelsPerUnit;
      setPositionFromValue(value);
    } else {
      setView(current => ({
        ...current,
        center: Math.max(
          -MAX_ABS_POSITION,
          Math.min(
            MAX_ABS_POSITION,
            activeDrag.startCenter - (x - activeDrag.startX) / activeDrag.pixelsPerUnit,
          ),
        ),
      }));
    }
  };

  const pointerUp = (event: PointerEvent<SVGSVGElement>) => {
    const activeDrag = drag.current;
    if (!activeDrag || activeDrag.pointerId !== event.pointerId) return;
    drag.current = null;
    if (activeDrag.element.hasPointerCapture(activeDrag.pointerId)) {
      activeDrag.element.releasePointerCapture(activeDrag.pointerId);
    }
  };

  const keyDown = (event: KeyboardEvent<SVGGElement>) => {
    if (event.key === 'ArrowLeft' || event.key === 'ArrowRight') {
      event.preventDefault();
      const direction = event.key === 'ArrowRight' ? 1 : -1;
      const step = (event.shiftKey ? 0.1 : 1) / denominator;
      const next = position.value + direction * step;
      const currentTargetId = position.kind === 'approximate' ? undefined : position.id;
      const availableTargets = event.shiftKey
        ? targets.filter(target => target.kind === 'irrational' && target.id !== currentTargetId)
        : snapTargets;
      setPositionFromValue(next, availableTargets);
    } else if (event.key === '+' || event.key === '=') {
      event.preventDefault();
      zoomAt(VIEW_WIDTH / 2, 1.2);
    } else if (event.key === '-') {
      event.preventDefault();
      zoomAt(VIEW_WIDTH / 2, 1 / 1.2);
    }
  };

  const labelledTicks = new Set<string>();
  let lastLabelX = Number.NEGATIVE_INFINITY;
  for (const tick of ticks) {
    const x = xForValue(tick.value);
    if (tick.denominator === 1 || x - lastLabelX >= 54) {
      labelledTicks.add(tick.id);
      lastLabelX = x;
    }
  }

  const verdict = position.kind === 'rational'
    ? 'Rational point'
    : position.kind === 'irrational'
      ? 'Irrational target'
      : 'Unsnapped position';
  const explanation = position.kind === 'rational'
    ? `${position.label} is selected exactly.`
    : position.kind === 'irrational'
      ? `The marker names ${position.label}; its plotted coordinate is approximate.`
      : `The marker is at ${formatNumberLinePosition(position)}; no exact value is selected.`;
  const ariaValueText = position.kind === 'rational'
    ? `${position.label}, rational`
    : position.kind === 'irrational'
      ? `${position.label}, irrational target, coordinate approximately ${position.value.toFixed(4)}`
      : `${formatNumberLinePosition(position)}, no exact value selected`;

  return (
    <InstrumentFrame caption={caption} onReset={reset}>
      <div className="flex flex-wrap items-center justify-between gap-2 border-b border-border px-4 py-2.5">
        <p className="text-sm text-muted-foreground">Marker: {formatNumberLinePosition(position)}</p>
        <div className="flex items-center gap-2">
          <button
            type="button"
            aria-label="Zoom out"
            onClick={() => zoomAt(VIEW_WIDTH / 2, 1 / 1.2)}
            className="rounded border border-border bg-background px-3 py-1 font-mono text-sm focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          >
            −
          </button>
          <button
            type="button"
            aria-label="Zoom in"
            onClick={() => zoomAt(VIEW_WIDTH / 2, 1.2)}
            className="rounded border border-border bg-background px-3 py-1 font-mono text-sm focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          >
            +
          </button>
          <button
            type="button"
            onClick={reset}
            className="rounded border border-border bg-background px-2.5 py-1 font-mono text-xs focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          >
            Reset
          </button>
        </div>
      </div>
      <InstrumentHint>
        Drag the marker to move it; drag the open axis to pan. Use the wheel or zoom controls to change scale. Arrow keys move the marker; Shift makes smaller steps.
      </InstrumentHint>
      <DraftingStage onKeyReset={reset} className="!h-auto">
        <svg
          ref={svgRef}
          viewBox={`0 0 ${VIEW_WIDTH} ${VIEW_HEIGHT}`}
          preserveAspectRatio="xMidYMid meet"
          role="group"
          aria-label="Interactive number line with rational ticks and named irrational positions"
          className="aspect-[40/9] h-auto w-full touch-none text-foreground"
          onPointerDown={pointerDown}
          onPointerMove={pointerMove}
          onPointerUp={pointerUp}
          onPointerCancel={pointerUp}
        >
          <line
            x1={AXIS_START}
            x2={AXIS_END}
            y1={AXIS_Y}
            y2={AXIS_Y}
            className="stroke-foreground"
            strokeWidth="1.5"
            vectorEffect="non-scaling-stroke"
          />
          {ticks.map((tick) => {
            const x = xForValue(tick.value);
            return (
              <g key={tick.id} aria-hidden="true">
                <line
                  x1={x}
                  x2={x}
                  y1={tick.denominator === 1 ? AXIS_Y - 15 : AXIS_Y - 9}
                  y2={AXIS_Y + 12}
                  className={tick.denominator === 1 ? 'stroke-foreground' : 'stroke-border'}
                  strokeWidth={tick.denominator === 1 ? 1.5 : 1}
                  vectorEffect="non-scaling-stroke"
                />
                {labelledTicks.has(tick.id) && (
                  <text
                    x={x}
                    y={AXIS_Y + 31}
                    textAnchor="middle"
                    className="fill-muted-foreground font-mono max-[480px]:text-2xl"
                    fontSize="12"
                  >
                    {tick.label}
                  </text>
                )}
              </g>
            );
          })}
          {targets.map((target) => {
            const x = xForValue(target.value);
            if (x < AXIS_START || x > AXIS_END) return null;
            return (
              <g key={target.id} aria-hidden="true">
                <line
                  x1={x}
                  x2={x}
                  y1="46"
                  y2={AXIS_Y}
                  className="stroke-primary"
                  strokeDasharray="3 4"
                  strokeWidth="1.5"
                  vectorEffect="non-scaling-stroke"
                />
                <text
                  x={x}
                  y="37"
                  textAnchor="middle"
                  className="fill-primary font-mono max-[480px]:text-2xl"
                  fontSize="14"
                >
                  {target.label}
                </text>
              </g>
            );
          })}
          <g
            role="slider"
            aria-label="Current number-line position"
            aria-orientation="horizontal"
            aria-valuemin={-1000000}
            aria-valuemax={1000000}
            aria-valuenow={position.value}
            aria-valuetext={ariaValueText}
            tabIndex={0}
            onKeyDown={keyDown}
            className="cursor-ew-resize outline-none focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          >
            <line
              x1={xForValue(position.value)}
              x2={xForValue(position.value)}
              y1="68"
              y2={AXIS_Y}
              className="stroke-primary"
              strokeWidth="2"
              vectorEffect="non-scaling-stroke"
            />
            <circle
              cx={xForValue(position.value)}
              cy={AXIS_Y}
              r="8"
              className="fill-primary stroke-background"
              strokeWidth="2"
              vectorEffect="non-scaling-stroke"
            />
          </g>
        </svg>
      </DraftingStage>
      <InstrumentReadout
        summary={formatNumberLinePosition(position)}
        verdict={verdict}
        explanation={explanation}
      >
        <span>{denominator === 1 ? 'Integer ticks' : `Fractions through denominator ${denominator}`}</span>
      </InstrumentReadout>
    </InstrumentFrame>
  );
}
