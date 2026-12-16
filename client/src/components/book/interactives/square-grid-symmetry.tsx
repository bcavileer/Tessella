import { useId, useRef, useState } from 'react';
import {
  GRID_UNIT,
  clampCoord,
  describeGridMove,
  normalizeMirrorAngle,
  normalizeTurnAngle,
  snapGridAngle,
  snapGridPosition,
  squareGridMotion,
} from '@/lib/book/square-grid-motion';
import type { GridMove } from '@/lib/book/square-grid-motion';
import { DragHandle, MotionOverlay } from './motion-overlay';
import type { SheetDragEvent } from './motion-overlay';

const VIEW_BOX = '-2.6 -1.45 6.2 3.9';
const TRACKED_CENTER = { x: 1.5, y: 0.5 };
const TURN_ARC_RADIUS = 1.05;
const MIRROR_TILT_RADIUS = 1.25;

const startingMoves = {
  slide: { kind: 'slide', x: 50, y: 0 },
  turn: { kind: 'turn', x: 50, y: 50, angle: 90 },
  mirror: { kind: 'mirror', x: 50, y: 25, angle: 0 },
} as const satisfies Record<GridMove['kind'], GridMove>;

const moveKinds = ['slide', 'turn', 'mirror'] as const;
const moveLabels: Record<GridMove['kind'], string> = {
  slide: 'Slide',
  turn: 'Turn',
  mirror: 'Mirror',
};

const modeHints: Record<GridMove['kind'], string> = {
  slide: 'Drag anywhere on the sheet to slide it. Nearby whole-tile shifts snap on release.',
  turn: 'Drag the Pin to move the centre of rotation; drag the angle handle or sheet to turn.',
  mirror: 'Drag the mirror line to shift it; drag the Tilt handle to rotate the axis.',
};

const verdicts = {
  match: [
    'Symmetry',
    'Every moved line lands on a reference line. The tracked square moved, yet the whole grid is unchanged.',
  ],
  offset: [
    'Not a symmetry',
    'The edges run in the right directions, but the moved corners miss the reference corners.',
  ],
  directions: [
    'Not a symmetry',
    'The moved edges cross the reference grid at a slant.',
  ],
} as const;

const gridPath = Array.from({ length: 19 }, (_, i) => i - 9)
  .map((i) => `M${i} -9V9 M-9 ${i}H9`)
  .join(' ');

// One plain square is highlighted solely to track where a single tile goes
// while the tiling as a whole consists of identical unmarked squares.
const referenceGeometry = (
  <>
    <path d={gridPath} fill="none" strokeOpacity=".28" strokeWidth="1.15" vectorEffect="non-scaling-stroke" />
    <rect
      x="1"
      y="0"
      width="1"
      height="1"
      fill="currentColor"
      fillOpacity=".07"
      strokeWidth="2"
      vectorEffect="non-scaling-stroke"
    />
    <path d="M1 0 L1.24 0 L1 0.24 Z" fill="currentColor" fillOpacity=".45" stroke="none" />
  </>
);

const movedGeometry = (
  <>
    <path
      d={gridPath}
      fill="none"
      strokeDasharray="6 4"
      strokeOpacity=".88"
      strokeWidth="1.5"
      vectorEffect="non-scaling-stroke"
    />
    <rect
      x="1"
      y="0"
      width="1"
      height="1"
      fill="currentColor"
      fillOpacity=".16"
      strokeDasharray="6 3"
      strokeWidth="2.5"
      vectorEffect="non-scaling-stroke"
    />
    <path d="M1 0 L1.24 0 L1 0.24 Z" fill="currentColor" fillOpacity=".85" stroke="none" />
  </>
);

const centralLandmarks = [
  { x: 0.5, y: 0.5, kind: 'centre' },
  { x: 0, y: 0, kind: 'corner' },
  { x: 1, y: 0, kind: 'corner' },
  { x: 0, y: 1, kind: 'corner' },
  { x: 1, y: 1, kind: 'corner' },
  { x: 0.5, y: 0, kind: 'edge' },
  { x: 1, y: 0.5, kind: 'edge' },
  { x: 0.5, y: 1, kind: 'edge' },
  { x: 0, y: 0.5, kind: 'edge' },
] as const;

function toHundredths(tileUnits: number) {
  return clampCoord(tileUnits * GRID_UNIT);
}

function SvgTag({
  x,
  y,
  text,
  width,
  accent = false,
}: {
  x: number;
  y: number;
  text: string;
  width: number;
  accent?: boolean;
}) {
  return (
    <g transform={`translate(${x} ${y})`} className="pointer-events-none select-none">
      <rect
        x={-width / 2}
        y={-0.115}
        width={width}
        height={0.23}
        rx={0.04}
        className={accent ? 'fill-card stroke-primary' : 'fill-card stroke-border'}
        strokeWidth="1.25"
        vectorEffect="non-scaling-stroke"
      />
      <text
        y={0.045}
        textAnchor="middle"
        fontSize="0.135"
        className="fill-foreground font-mono"
        stroke="none"
      >
        {text}
      </text>
    </g>
  );
}

function ArrowHead({ x1, y1, x2, y2, colorClass }: {
  x1: number;
  y1: number;
  x2: number;
  y2: number;
  colorClass: string;
}) {
  const dx = x2 - x1;
  const dy = y2 - y1;
  const length = Math.hypot(dx, dy);
  if (length < 0.16) return null;
  const angle = (Math.atan2(dy, dx) * 180) / Math.PI;
  return (
    <path
      d="M-0.15 -0.075 L0 0 L-0.15 0.075"
      transform={`translate(${x2} ${y2}) rotate(${angle})`}
      fill="none"
      className={colorClass}
      strokeWidth="2"
      strokeLinecap="round"
      strokeLinejoin="round"
      vectorEffect="non-scaling-stroke"
    />
  );
}

function turnArcPath(cx: number, cy: number, radius: number, angleDeg: number) {
  const norm = ((angleDeg % 360) + 360) % 360;
  if (norm === 0) return '';
  const rad = (norm * Math.PI) / 180;
  const ex = cx + radius * Math.cos(rad);
  const ey = cy + radius * Math.sin(rad);
  const largeArc = norm > 180 ? 1 : 0;
  return `M${cx + radius} ${cy} A${radius} ${radius} 0 ${largeArc} 1 ${ex} ${ey}`;
}

export function SquareGridSymmetry({ caption }: { caption: string }) {
  const radioName = useId();
  const [move, setMove] = useState<GridMove>(startingMoves.slide);
  const sheetStartRef = useRef<GridMove>(startingMoves.slide);

  const motion = squareGridMotion(move);
  const { summary } = describeGridMove(move);
  const [verdict, explanation] = verdicts[motion.status];
  const movedCenter = motion.apply(TRACKED_CENTER.x, TRACKED_CENTER.y);

  const goldStroke = { stroke: 'hsl(var(--mosaic-gold))' };
  const goldFill = { fill: 'hsl(var(--mosaic-gold))' };

  function handleSheetDrag(drag: SheetDragEvent) {
    if (drag.phase === 'start') {
      sheetStartRef.current = move;
      return;
    }
    const base = sheetStartRef.current;
    if (base.kind === 'slide') {
      const next: GridMove = {
        kind: 'slide',
        x: clampCoord(base.x + drag.dx * GRID_UNIT),
        y: clampCoord(base.y + drag.dy * GRID_UNIT),
      };
      setMove(drag.phase === 'end' ? snapGridPosition(next) : next);
      return;
    }
    if (base.kind === 'turn') {
      const px = base.x / GRID_UNIT;
      const py = base.y / GRID_UNIT;
      if (Math.hypot(drag.startX - px, drag.startY - py) < 0.15) return;
      const startTheta = Math.atan2(drag.startY - py, drag.startX - px);
      const nowTheta = Math.atan2(drag.y - py, drag.x - px);
      const deltaDeg = ((nowTheta - startTheta) * 180) / Math.PI;
      const angle = normalizeTurnAngle(base.angle + deltaDeg);
      const next: GridMove = {
        ...base,
        angle: drag.phase === 'end' ? normalizeTurnAngle(snapGridAngle(angle, 90, 4)) : angle,
      };
      setMove(next);
      return;
    }
    // Mirror mode: dragging anywhere on the sheet slides the mirror line perpendicularly.
    const rad = (base.angle * Math.PI) / 180;
    const nx = -Math.sin(rad);
    const ny = Math.cos(rad);
    const proj = drag.dx * nx + drag.dy * ny;
    const next: GridMove = {
      ...base,
      x: clampCoord(base.x + proj * nx * GRID_UNIT),
      y: clampCoord(base.y + proj * ny * GRID_UNIT),
    };
    setMove(drag.phase === 'end' ? snapGridPosition(next) : next);
  }

  let annotations = null;

  if (move.kind === 'slide') {
    const sx = move.x / GRID_UNIT;
    const sy = move.y / GRID_UNIT;
    const handleX = TRACKED_CENTER.x + sx;
    const handleY = TRACKED_CENTER.y + sy;
    annotations = (
      <>
        <circle cx={TRACKED_CENTER.x} cy={TRACKED_CENTER.y} r="0.06" className="fill-foreground/70" />
        <line
          x1={TRACKED_CENTER.x}
          y1={TRACKED_CENTER.y}
          x2={handleX}
          y2={handleY}
          className="stroke-primary"
          strokeWidth="2.2"
          vectorEffect="non-scaling-stroke"
        />
        <ArrowHead
          x1={TRACKED_CENTER.x}
          y1={TRACKED_CENTER.y}
          x2={handleX}
          y2={handleY}
          colorClass="stroke-primary"
        />
        <DragHandle
          key="slide-handle"
          label="Slide tracing sheet"
          valueText={summary}
          x={handleX}
          y={handleY}
          onMove={(x, y, released) => {
            const next: GridMove = {
              kind: 'slide',
              x: toHundredths(x - TRACKED_CENTER.x),
              y: toHundredths(y - TRACKED_CENTER.y),
            };
            setMove(released ? snapGridPosition(next) : next);
          }}
          onKeyNudge={(dx, dy) =>
            setMove((current) =>
              current.kind === 'slide'
                ? { ...current, x: clampCoord(current.x + dx), y: clampCoord(current.y + dy) }
                : current,
            )
          }
          onKeySnap={() => setMove(snapGridPosition)}
        >
          <circle
            r="0.13"
            className="fill-background stroke-primary"
            strokeWidth="2.2"
            vectorEffect="non-scaling-stroke"
          />
          <circle r="0.045" className="fill-primary" />
          <SvgTag x={0} y={-0.27} text="Drag" width={0.5} accent />
        </DragHandle>
      </>
    );
  } else if (move.kind === 'turn') {
    const px = move.x / GRID_UNIT;
    const py = move.y / GRID_UNIT;
    const rad = (move.angle * Math.PI) / 180;
    const knobX = px + TURN_ARC_RADIUS * Math.cos(rad);
    const knobY = py + TURN_ARC_RADIUS * Math.sin(rad);
    const arc = turnArcPath(px, py, TURN_ARC_RADIUS, move.angle);
    const showEdgeHint = move.x === 50 && move.y === 50 && move.angle === 90;

    annotations = (
      <>
        {centralLandmarks.map((mark) => (
          <circle
            key={`${mark.x}-${mark.y}`}
            cx={mark.x}
            cy={mark.y}
            r={mark.kind === 'edge' ? 0.055 : 0.04}
            fill="none"
            className="stroke-foreground/50"
            strokeWidth="1.4"
            vectorEffect="non-scaling-stroke"
          />
        ))}
        {showEdgeHint && (
          <g className="pointer-events-none select-none">
            <line
              x1="0.5"
              y1="-0.08"
              x2="0.5"
              y2="-0.67"
              className="stroke-foreground/60"
              strokeWidth="1.2"
              vectorEffect="non-scaling-stroke"
            />
            <SvgTag x={0.5} y={-0.8} text="edge midpoint" width={1.16} />
          </g>
        )}

        {/* Protractor ring with 90-degree ticks around the pin */}
        <circle
          cx={px}
          cy={py}
          r={TURN_ARC_RADIUS}
          fill="none"
          className="stroke-foreground/25"
          strokeDasharray="3 3"
          strokeWidth="1.2"
          vectorEffect="non-scaling-stroke"
        />
        {[0, 90, 180, 270].map((deg) => {
          const tRad = (deg * Math.PI) / 180;
          return (
            <line
              key={deg}
              x1={px + (TURN_ARC_RADIUS - 0.07) * Math.cos(tRad)}
              y1={py + (TURN_ARC_RADIUS - 0.07) * Math.sin(tRad)}
              x2={px + (TURN_ARC_RADIUS + 0.07) * Math.cos(tRad)}
              y2={py + (TURN_ARC_RADIUS + 0.07) * Math.sin(tRad)}
              className="stroke-foreground/45"
              strokeWidth="1.4"
              vectorEffect="non-scaling-stroke"
            />
          );
        })}
        <line
          x1={px}
          y1={py}
          x2={px + TURN_ARC_RADIUS}
          y2={py}
          className="stroke-foreground/30"
          strokeDasharray="3 3"
          strokeWidth="1.2"
          vectorEffect="non-scaling-stroke"
        />
        {arc && (
          <path
            d={arc}
            fill="none"
            className="stroke-primary"
            strokeWidth="2.2"
            vectorEffect="non-scaling-stroke"
          />
        )}
        <line
          x1={px}
          y1={py}
          x2={knobX}
          y2={knobY}
          className="stroke-primary/60"
          strokeWidth="1.5"
          vectorEffect="non-scaling-stroke"
        />

        {/* Turn angle handle on the protractor arc */}
        <DragHandle
          key="turn-angle-handle"
          label="Turn tracing sheet"
          valueText={`${move.angle}°`}
          x={knobX}
          y={knobY}
          onMove={(x, y, released) => {
            const nextAngle = normalizeTurnAngle((Math.atan2(y - py, x - px) * 180) / Math.PI);
            setMove((current) =>
              current.kind === 'turn'
                ? {
                    ...current,
                    angle: released ? normalizeTurnAngle(snapGridAngle(nextAngle, 90, 4)) : nextAngle,
                  }
                : current,
            );
          }}
          onKeyNudge={(dx, dy, fine) => {
            const delta = (dx !== 0 ? dx : dy) > 0 ? (fine ? 1 : 5) : (fine ? -1 : -5);
            setMove((current) =>
              current.kind === 'turn'
                ? { ...current, angle: normalizeTurnAngle(current.angle + delta) }
                : current,
            );
          }}
          onKeySnap={() =>
            setMove((current) =>
              current.kind === 'turn'
                ? { ...current, angle: normalizeTurnAngle(snapGridAngle(current.angle, 90, 4)) }
                : current,
            )
          }
        >
          <circle
            r="0.13"
            className="fill-background stroke-primary"
            strokeWidth="2.2"
            vectorEffect="non-scaling-stroke"
          />
          <circle r="0.045" className="fill-primary" />
          <SvgTag x={0} y={0.27} text={`${move.angle}°`} width={0.48} accent />
        </DragHandle>

        {/* Rotation pin handle */}
        <DragHandle
          key="turn-pin-handle"
          label="Move rotation pin"
          valueText={summary}
          x={px}
          y={py}
          onMove={(x, y, released) => {
            const next: GridMove = {
              ...move,
              x: toHundredths(x),
              y: toHundredths(y),
            };
            setMove(released ? snapGridPosition(next) : next);
          }}
          onKeyNudge={(dx, dy) =>
            setMove((current) =>
              current.kind === 'turn'
                ? { ...current, x: clampCoord(current.x + dx), y: clampCoord(current.y + dy) }
                : current,
            )
          }
          onKeySnap={() => setMove(snapGridPosition)}
        >
          <circle
            r="0.13"
            className="fill-background"
            style={goldStroke}
            strokeWidth="2.4"
            vectorEffect="non-scaling-stroke"
          />
          <circle r="0.045" style={goldFill} />
          <SvgTag x={-0.37} y={0} text="Pin" width={0.4} />
        </DragHandle>
      </>
    );
  } else {
    const mx = move.x / GRID_UNIT;
    const my = move.y / GRID_UNIT;
    const norm = normalizeMirrorAngle(move.angle);
    const rad = (norm * Math.PI) / 180;
    const dx = Math.cos(rad);
    const dy = Math.sin(rad);
    // Place the Tilt handle on the left/upper side of the mirror so the tracked square stays unobstructed.
    const tiltX = mx - MIRROR_TILT_RADIUS * dx;
    const tiltY = my - MIRROR_TILT_RADIUS * dy;

    annotations = (
      <>
        {/* Reflection link connecting the tracked square and its mirror image */}
        <line
          x1={TRACKED_CENTER.x}
          y1={TRACKED_CENTER.y}
          x2={movedCenter.x}
          y2={movedCenter.y}
          className="stroke-primary/65"
          strokeDasharray="3 3"
          strokeWidth="1.5"
          vectorEffect="non-scaling-stroke"
        />
        <circle cx={TRACKED_CENTER.x} cy={TRACKED_CENTER.y} r="0.05" className="fill-foreground/70" />
        <circle cx={movedCenter.x} cy={movedCenter.y} r="0.05" className="fill-primary" />

        {/* Full-span drafted mirror axis */}
        <line
          x1={mx - 8 * dx}
          y1={my - 8 * dy}
          x2={mx + 8 * dx}
          y2={my + 8 * dy}
          style={goldStroke}
          strokeDasharray="10 4 2 4"
          strokeWidth="2.4"
          vectorEffect="non-scaling-stroke"
        />

        {/* Tilt handle along the mirror axis */}
        <DragHandle
          key="mirror-tilt-handle"
          label="Tilt mirror line"
          valueText={`${norm}°`}
          x={tiltX}
          y={tiltY}
          onMove={(x, y, released) => {
            const rawAngle = normalizeMirrorAngle((Math.atan2(y - my, x - mx) * 180) / Math.PI);
            const nextAngle = released
              ? normalizeMirrorAngle(snapGridAngle(rawAngle, 45, 5))
              : rawAngle;
            setMove((current) => {
              if (current.kind !== 'mirror') return current;
              const updated: GridMove = { ...current, angle: nextAngle };
              return released ? snapGridPosition(updated) : updated;
            });
          }}
          onKeyNudge={(kx, ky, fine) => {
            const delta = (kx !== 0 ? kx : ky) > 0 ? (fine ? 1 : 5) : (fine ? -1 : -5);
            setMove((current) =>
              current.kind === 'mirror'
                ? { ...current, angle: normalizeMirrorAngle(current.angle + delta) }
                : current,
            );
          }}
          onKeySnap={() =>
            setMove((current) => {
              if (current.kind !== 'mirror') return current;
              const snappedAngle = normalizeMirrorAngle(snapGridAngle(current.angle, 45, 5));
              return snapGridPosition({ ...current, angle: snappedAngle });
            })
          }
        >
          <circle
            r="0.12"
            className="fill-background stroke-primary"
            strokeWidth="2.2"
            vectorEffect="non-scaling-stroke"
          />
          <circle r="0.045" className="fill-primary" />
          <SvgTag x={0} y={-0.26} text={`Tilt ${norm}°`} width={0.78} accent />
        </DragHandle>

        {/* Mirror position handle */}
        <DragHandle
          key="mirror-pos-handle"
          label="Move mirror line"
          valueText={summary}
          x={mx}
          y={my}
          onMove={(x, y, released) => {
            const next: GridMove = {
              ...move,
              x: toHundredths(x),
              y: toHundredths(y),
            };
            setMove(released ? snapGridPosition(next) : next);
          }}
          onKeyNudge={(kx, ky) =>
            setMove((current) =>
              current.kind === 'mirror'
                ? { ...current, x: clampCoord(current.x + kx), y: clampCoord(current.y + ky) }
                : current,
            )
          }
          onKeySnap={() => setMove(snapGridPosition)}
        >
          <circle
            r="0.13"
            className="fill-background"
            style={goldStroke}
            strokeWidth="2.4"
            vectorEffect="non-scaling-stroke"
          />
          <circle r="0.045" style={goldFill} />
          <SvgTag x={0} y={0.28} text="Mirror" width={0.64} />
        </DragHandle>
      </>
    );
  }

  return (
    <figure className="overflow-hidden rounded-lg border border-border bg-card">
      <figcaption className="border-b border-border px-4 py-3 font-display text-lg">
        {caption}
      </figcaption>

      {/* Compact top instrument bar (fixed controls only so dragging never shifts the canvas) */}
      <div className="flex flex-wrap items-center justify-between gap-2 border-b border-border px-4 py-2.5 text-sm">
        <fieldset className="flex items-center gap-1" aria-label="Rigid motion">
          <legend className="sr-only">Rigid motion</legend>
          {moveKinds.map((kind) => {
            const active = move.kind === kind;
            return (
              <label
                key={kind}
                className={`cursor-pointer rounded border px-3 py-1 font-mono text-xs uppercase tracking-wider transition-colors focus-within:outline focus-within:outline-2 focus-within:outline-ring ${
                  active
                    ? 'border-primary bg-primary text-primary-foreground'
                    : 'border-border bg-background text-foreground hover:border-primary/60'
                }`}
              >
                <input
                  type="radio"
                  name={radioName}
                  checked={active}
                  onChange={() => setMove(startingMoves[kind])}
                  className="sr-only"
                />
                {moveLabels[kind]}
              </label>
            );
          })}
        </fieldset>

        <button
          type="button"
          onClick={() => setMove(startingMoves[move.kind])}
          className="rounded border border-border bg-background px-2.5 py-1 font-mono text-xs text-foreground hover:border-primary/60 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
        >
          Reset
        </button>
      </div>

      {/* Full-width direct-manipulation drafting canvas */}
      <div className="min-w-0 bg-background">
        <MotionOverlay
          viewBox={VIEW_BOX}
          transform={motion.matrix}
          referenceGeometry={referenceGeometry}
          movedGeometry={movedGeometry}
          description="Fixed solid square grid overlaid by a movable dashed tracing sheet. One square is shaded with a corner mark to track where it moves."
          onSheetDrag={handleSheetDrag}
          annotations={annotations}
        />
      </div>

      {/* Legend + optional single fine-angle scrubber for Turn / Mirror */}
      <div className="flex flex-wrap items-center justify-between gap-x-6 gap-y-2 border-t border-border px-4 py-2.5 text-xs">
        <div className="flex flex-wrap items-center gap-x-4 gap-y-1.5 font-mono text-muted-foreground">
          <span className="flex items-center gap-1.5">
            <span className="w-4 border-t border-foreground/50" />
            Reference
          </span>
          <span className="flex items-center gap-1.5">
            <span className="w-4 border-t-2 border-dashed border-primary" />
            Moved sheet
          </span>
          <span className="flex items-center gap-1.5">
            <span className="h-3 w-3 border border-primary bg-primary/20" />
            Tracked square
          </span>
        </div>

        {move.kind === 'turn' && (
          <label className="flex min-w-[12rem] flex-1 items-center gap-3 sm:max-w-xs">
            <span className="shrink-0 font-mono text-foreground">Angle</span>
            <input
              type="range"
              min={0}
              max={360}
              step={1}
              value={move.angle}
              aria-label="Turn angle"
              aria-valuetext={`${move.angle}°`}
              onChange={(event) =>
                setMove({ ...move, angle: event.currentTarget.valueAsNumber })
              }
              onPointerUp={() =>
                setMove((current) =>
                  current.kind === 'turn'
                    ? { ...current, angle: snapGridAngle(current.angle, 90, 4) }
                    : current,
                )
              }
              className="h-7 w-full cursor-ew-resize accent-primary"
            />
            <span className="w-10 shrink-0 text-right font-mono tabular-nums text-foreground">
              {move.angle}°
            </span>
          </label>
        )}

        {move.kind === 'mirror' && (
          <label className="flex min-w-[12rem] flex-1 items-center gap-3 sm:max-w-xs">
            <span className="shrink-0 font-mono text-foreground">Tilt</span>
            <input
              type="range"
              min={0}
              max={180}
              step={1}
              value={move.angle}
              aria-label="Mirror tilt"
              aria-valuetext={`${normalizeMirrorAngle(move.angle)}°`}
              onChange={(event) =>
                setMove({ ...move, angle: event.currentTarget.valueAsNumber })
              }
              onPointerUp={() =>
                setMove((current) => {
                  if (current.kind !== 'mirror') return current;
                  const snappedAngle = snapGridAngle(current.angle, 45, 5);
                  return snapGridPosition({ ...current, angle: snappedAngle });
                })
              }
              className="h-7 w-full cursor-ew-resize accent-primary"
            />
            <span className="w-10 shrink-0 text-right font-mono tabular-nums text-foreground">
              {normalizeMirrorAngle(move.angle)}°
            </span>
          </label>
        )}

        {move.kind === 'slide' && (
          <span className="text-muted-foreground">{modeHints.slide}</span>
        )}
      </div>

      {move.kind !== 'slide' && (
        <p className="border-t border-border/60 bg-muted/25 px-4 py-1.5 text-xs text-muted-foreground">
          {modeHints[move.kind]}
        </p>
      )}

      {/* Two-condition diagnostic readout */}
      <div className="space-y-2 border-t border-border px-4 py-3 text-sm">
        <div className="flex flex-wrap items-center gap-x-5 gap-y-1 font-mono text-xs">
          <span className="text-foreground tabular-nums">{summary}</span>
          <span className="flex items-center gap-1.5">
            <span className="text-muted-foreground">Edges:</span>
            <span className={motion.aligned ? 'font-medium text-primary' : 'font-medium text-destructive'}>
              {motion.aligned ? '✓ Aligned' : '✗ Slanted'}
            </span>
          </span>
          <span className="flex items-center gap-1.5">
            <span className="text-muted-foreground">Corners:</span>
            <span className={motion.cornersMatch ? 'font-medium text-primary' : 'font-medium text-destructive'}>
              {motion.cornersMatch ? '✓ Coincide' : '✗ Displaced'}
            </span>
          </span>
        </div>
        <p role="status" className="text-sm">
          <strong className="font-mono">{verdict}</strong>
          <span className="text-muted-foreground"> — {explanation}</span>
        </p>
      </div>
    </figure>
  );
}
