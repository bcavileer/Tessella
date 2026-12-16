import { useRef, useState } from 'react';
import {
  GRID_UNIT,
  clampCoord,
  describeGridMove,
  normalizeMirrorAngle,
  normalizeTurnAngle,
  snapGridAngle,
  snapGridPosition,
  squareGridMotion,
} from './motion';
import type { GridMove } from './motion';
import { DragHandle, MotionOverlay } from '@/instrument-kit/motion-overlay';
import type { SheetDragEvent } from '@/instrument-kit/motion-overlay';
import { ArrowHead, DraftingStage, SvgTag } from '@/instrument-kit/drafting-stage';
import {
  InstrumentFrame,
  InstrumentHint,
  InstrumentLegend,
  InstrumentReadout,
  InstrumentScrubber,
  InstrumentToolbar,
} from '@/instrument-kit/instrument-chrome';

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
    <InstrumentFrame
      caption={caption}
      onReset={() => setMove((current) => startingMoves[current.kind])}
    >
      <InstrumentToolbar
        label="Rigid motion"
        modes={moveKinds.map((kind) => ({ key: kind, label: moveLabels[kind] }))}
        value={move.kind}
        onChange={(kind) => setMove(startingMoves[kind])}
        onReset={() => setMove(startingMoves[move.kind])}
      />

      <DraftingStage onKeyReset={() => setMove((current) => startingMoves[current.kind])}>
        <MotionOverlay
          viewBox={VIEW_BOX}
          transform={motion.matrix}
          referenceGeometry={referenceGeometry}
          movedGeometry={movedGeometry}
          description="Fixed solid square grid overlaid by a movable dashed tracing sheet. One square is shaded with a corner mark to track where it moves."
          onSheetDrag={handleSheetDrag}
          annotations={annotations}
        />
      </DraftingStage>

      <div className="flex flex-wrap items-center justify-between gap-x-6 gap-y-2 border-t border-border px-4 py-2.5 text-xs">
        <InstrumentLegend>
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
        </InstrumentLegend>

        {move.kind === 'turn' && (
          <InstrumentScrubber
            label="Turn angle"
            value={move.angle}
            min={0}
            max={360}
            format={(angle) => `${angle}°`}
            onChange={(angle) => setMove((current) =>
              current.kind === 'turn' ? { ...current, angle } : current)}
            onRelease={() => setMove((current) => {
              if (current.kind !== 'turn') return current;
              const snappedAngle = snapGridAngle(current.angle, 90, 4);
              const angle =
                snappedAngle === 0 && current.angle > 180
                  ? 360
                  : normalizeTurnAngle(snappedAngle);
              return { ...current, angle };
            })}
          />
        )}

        {move.kind === 'mirror' && (
          <InstrumentScrubber
            label="Mirror tilt"
            value={move.angle}
            min={0}
            max={180}
            format={(angle) => `${normalizeMirrorAngle(angle)}°`}
            onChange={(angle) => setMove((current) =>
              current.kind === 'mirror' ? { ...current, angle } : current)}
            onRelease={() => setMove((current) => {
              if (current.kind !== 'mirror') return current;
              const snappedAngle = snapGridAngle(current.angle, 45, 5);
              return snapGridPosition({ ...current, angle: snappedAngle });
            })}
          />
        )}

        {move.kind === 'slide' && <p className="text-muted-foreground">{modeHints.slide}</p>}
      </div>

      {move.kind !== 'slide' && <InstrumentHint>{modeHints[move.kind]}</InstrumentHint>}

      <InstrumentReadout summary={summary} verdict={verdict} explanation={explanation}>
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
      </InstrumentReadout>
    </InstrumentFrame>
  );
}
