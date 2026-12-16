import { createContext, useContext, useRef } from 'react';
import type { KeyboardEvent, ReactNode } from 'react';

interface PointerCapture {
  element: SVGElement;
  pointerId: number;
}

interface DraftingStageContextValue {
  capturePointer: (element: SVGElement, pointerId: number) => void;
  releasePointer: (pointerId: number) => void;
}

const DraftingStageContext = createContext<DraftingStageContextValue | null>(null);

export const DRAFTING_STAGE_CLASS =
  'block h-[18rem] w-full select-none overflow-hidden bg-background sm:h-[23rem]';

export function useDraftingStagePointerCapture(): DraftingStageContextValue {
  const context = useContext(DraftingStageContext);
  if (!context) throw new Error('Pointer capture must be used inside a DraftingStage.');
  return context;
}

export function DraftingStage({
  children,
  onKeyReset,
  className = '',
}: {
  children: ReactNode;
  onKeyReset?: () => void;
  className?: string;
}) {
  const captures = useRef(new Map<number, PointerCapture>());

  const capturePointer = (element: SVGElement, pointerId: number) => {
    element.setPointerCapture(pointerId);
    captures.current.set(pointerId, { element, pointerId });
    element.focus({ preventScroll: true });
  };

  const releasePointer = (pointerId: number) => {
    const capture = captures.current.get(pointerId);
    if (!capture) return;
    captures.current.delete(pointerId);
    if (capture.element.hasPointerCapture(pointerId)) capture.element.releasePointerCapture(pointerId);
  };

  const handleKeyDown = (event: KeyboardEvent<HTMLDivElement>) => {
    if (event.key !== 'Escape' || !onKeyReset) return;
    event.preventDefault();
    event.stopPropagation();
    for (const pointerId of Array.from(captures.current.keys())) releasePointer(pointerId);
    onKeyReset();
  };

  return (
    <DraftingStageContext.Provider value={{ capturePointer, releasePointer }}>
      <div className={`${DRAFTING_STAGE_CLASS} ${className}`} onKeyDown={handleKeyDown}>
        {children}
      </div>
    </DraftingStageContext.Provider>
  );
}

export function SvgTag({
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

export function ArrowHead({ x1, y1, x2, y2, colorClass }: {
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
