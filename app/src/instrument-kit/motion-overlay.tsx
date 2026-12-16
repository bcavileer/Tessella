import { useId, useRef } from 'react';
import type { KeyboardEvent, PointerEvent, ReactNode } from 'react';
import { useDraftingStagePointerCapture } from './drafting-stage';

export interface SheetDragEvent {
  phase: 'start' | 'move' | 'end';
  startX: number;
  startY: number;
  x: number;
  y: number;
  dx: number;
  dy: number;
}

function svgPoint(svg: SVGSVGElement | null, clientX: number, clientY: number) {
  const matrix = svg?.getScreenCTM();
  return matrix ? new DOMPoint(clientX, clientY).matrixTransform(matrix.inverse()) : null;
}

export function MotionOverlay({
  description,
  viewBox,
  referenceGeometry,
  movedGeometry,
  transform,
  annotations,
  onSheetDrag,
  sheetCursor = 'cursor-grab active:cursor-grabbing',
}: {
  description: string;
  viewBox: string;
  referenceGeometry: ReactNode;
  movedGeometry: ReactNode;
  transform: string;
  annotations: ReactNode;
  onSheetDrag?: (drag: SheetDragEvent) => void;
  sheetCursor?: string;
}) {
  const descriptionId = useId();
  const sheetGrab = useRef<{ id: number; startX: number; startY: number } | null>(null);
  const { capturePointer, releasePointer } = useDraftingStagePointerCapture();

  function moveSheet(event: PointerEvent<SVGSVGElement>, phase: 'move' | 'end') {
    if (!onSheetDrag || sheetGrab.current?.id !== event.pointerId) return;
    const point = svgPoint(event.currentTarget, event.clientX, event.clientY);
    if (point) {
      onSheetDrag({
        phase,
        startX: sheetGrab.current.startX,
        startY: sheetGrab.current.startY,
        x: point.x,
        y: point.y,
        dx: point.x - sheetGrab.current.startX,
        dy: point.y - sheetGrab.current.startY,
      });
    }
    if (phase === 'end') {
      sheetGrab.current = null;
      releasePointer(event.pointerId);
    }
  }

  return (
    <svg
      viewBox={viewBox}
      preserveAspectRatio="xMidYMid meet"
      aria-labelledby={descriptionId}
      role="img"
      tabIndex={onSheetDrag ? -1 : undefined}
      className={`block h-full w-full select-none overflow-hidden ${onSheetDrag ? `touch-none ${sheetCursor}` : ''}`}
      onPointerDown={(event) => {
        if (!onSheetDrag || event.button !== 0 || sheetGrab.current) return;
        const point = svgPoint(event.currentTarget, event.clientX, event.clientY);
        if (!point) return;
        sheetGrab.current = { id: event.pointerId, startX: point.x, startY: point.y };
        capturePointer(event.currentTarget, event.pointerId);
        onSheetDrag({
          phase: 'start',
          startX: point.x,
          startY: point.y,
          x: point.x,
          y: point.y,
          dx: 0,
          dy: 0,
        });
      }}
      onPointerMove={(event) => moveSheet(event, 'move')}
      onPointerUp={(event) => moveSheet(event, 'end')}
      onLostPointerCapture={(event) => {
        if (sheetGrab.current?.id === event.pointerId) sheetGrab.current = null;
        releasePointer(event.pointerId);
      }}
    >
      <title id={descriptionId}>{description}</title>
      <g className="text-foreground" stroke="currentColor">{referenceGeometry}</g>
      <g className="text-primary" stroke="currentColor" transform={transform}>
        {movedGeometry}
      </g>
      {annotations}
    </svg>
  );
}

export function DragHandle({
  label,
  valueText,
  x,
  y,
  hitRadius = 0.42,
  onMove,
  onKeyNudge,
  onKeySnap,
  step = 5,
  fineStep = 1,
  children,
}: {
  label: string;
  valueText?: string;
  x: number;
  y: number;
  hitRadius?: number;
  onMove: (x: number, y: number, released: boolean) => void;
  onKeyNudge?: (dx: number, dy: number, fine: boolean) => void;
  onKeySnap?: () => void;
  step?: number;
  fineStep?: number;
  children: ReactNode;
}) {
  const grab = useRef<{ id: number; dx: number; dy: number } | null>(null);
  const { capturePointer, releasePointer } = useDraftingStagePointerCapture();

  function move(event: PointerEvent<SVGGElement>, released: boolean) {
    if (grab.current?.id !== event.pointerId) return;
    const point = svgPoint(event.currentTarget.ownerSVGElement, event.clientX, event.clientY);
    if (point) onMove(point.x + grab.current.dx, point.y + grab.current.dy, released);
    if (released) {
      grab.current = null;
      releasePointer(event.pointerId);
    }
  }

  function handleKeyDown(event: KeyboardEvent<SVGGElement>) {
    if (event.key === 'Enter' || event.key === ' ') {
      if (onKeySnap) {
        event.preventDefault();
        onKeySnap();
      }
      return;
    }
    if (!onKeyNudge) return;
    const distance = event.shiftKey ? fineStep : step;
    if (event.key === 'ArrowRight') { event.preventDefault(); onKeyNudge(distance, 0, event.shiftKey); }
    else if (event.key === 'ArrowLeft') { event.preventDefault(); onKeyNudge(-distance, 0, event.shiftKey); }
    else if (event.key === 'ArrowDown') { event.preventDefault(); onKeyNudge(0, distance, event.shiftKey); }
    else if (event.key === 'ArrowUp') { event.preventDefault(); onKeyNudge(0, -distance, event.shiftKey); }
  }

  return (
    <g
      transform={`translate(${x} ${y})`}
      tabIndex={0}
      role="button"
      aria-label={valueText ? `${label}: ${valueText}` : label}
      aria-keyshortcuts="ArrowLeft ArrowRight ArrowUp ArrowDown Shift+ArrowLeft Shift+ArrowRight Shift+ArrowUp Shift+ArrowDown Enter Space"
      className="touch-none cursor-grab active:cursor-grabbing outline-none focus-visible:opacity-100 [&:focus-visible_.drag-focus-ring]:opacity-100"
      onPointerDown={(event) => {
        if (event.button !== 0 || grab.current) return;
        event.stopPropagation();
        const point = svgPoint(event.currentTarget.ownerSVGElement, event.clientX, event.clientY);
        if (!point) return;
        grab.current = { id: event.pointerId, dx: x - point.x, dy: y - point.y };
        capturePointer(event.currentTarget, event.pointerId);
      }}
      onPointerMove={(event) => {
        event.stopPropagation();
        move(event, false);
      }}
      onPointerUp={(event) => {
        event.stopPropagation();
        move(event, true);
      }}
      onLostPointerCapture={(event) => {
        if (grab.current?.id === event.pointerId) grab.current = null;
        releasePointer(event.pointerId);
      }}
      onKeyDown={handleKeyDown}
    >
      <title>{label}</title>
      <circle r={hitRadius} fill="transparent" />
      <circle
        r="0.24"
        fill="none"
        className="drag-focus-ring stroke-ring opacity-0"
        strokeWidth="2"
        strokeDasharray="3 2"
        vectorEffect="non-scaling-stroke"
      />
      {children}
    </g>
  );
}
