import { useState } from 'react';
import { ENDPOINTS, nearestEndpoint, readMidpoint, shiftEndpoint } from './model';
import { fractionLabel, fractionValue } from '../number-line-types';
import { FigureBar, SvgLabel, useNarrowStage } from '../figure-parts';
import { DragHandle } from '@/instrument-kit/motion-overlay';
import { DraftingStage } from '@/instrument-kit/drafting-stage';
import {
  InstrumentFrame,
  InstrumentHint,
  InstrumentLegend,
  InstrumentReadout,
} from '@/instrument-kit/instrument-chrome';

// Drawing units per unit of the number line.
const UNIT = 4.8;
const HANDLE_Y = -0.7;
const INITIAL = { first: 7, second: 11 } as const;
const LARGEST_MARKED_DENOMINATOR = Math.max(...ENDPOINTS.map((point) => point.denominator));

function halfArc(from: number, to: number, below: boolean): string {
  const radius = (to - from) / 2;
  const sweep = below ? 0 : 1;
  return `M${from} 0 A${radius} ${Math.min(radius, 0.42)} 0 0 ${sweep} ${to} 0`;
}

export function Midpoint({ caption }: { caption: string }) {
  const [first, setFirst] = useState<number>(INITIAL.first);
  const [second, setSecond] = useState<number>(INITIAL.second);
  const narrow = useNarrowStage();
  const textScale = narrow ? 1.6 : 0.85;

  const reset = () => {
    setFirst(INITIAL.first);
    setSecond(INITIAL.second);
  };

  const { low, high, midpoint, marked } = readMidpoint(first, second);
  const x = (index: number) => fractionValue(ENDPOINTS[index]) * UNIT;
  const lowX = fractionValue(low) * UNIT;
  const highX = fractionValue(high) * UNIT;
  const midX = fractionValue(midpoint) * UNIT;
  const between = `${fractionLabel(midpoint)} lies strictly between ${fractionLabel(low)} and ${fractionLabel(high)}, half the gap from each, so ${fractionLabel(high)} is not the next fraction after ${fractionLabel(low)}.`;
  const offGrid = marked
    ? ' It is one of the marked fractions; move an endpoint closer to find a midpoint that is not.'
    : ` Its denominator, ${midpoint.denominator}, is larger than ${LARGEST_MARKED_DENOMINATOR}, so no mark names it.`;

  const viewTop = HANDLE_Y - 0.25;
  const viewBottom = 0.75 + 0.3 * textScale;

  const handle = (index: number, other: number, setIndex: (value: number) => void, name: string) => {
    // The lower endpoint is labelled to its left and the higher to its right, so adjacent labels never collide.
    const leftward = index < other;
    const text = `${name} = ${fractionLabel(ENDPOINTS[index])}`;
    const width = text.length * 0.12 * textScale;
    const labelX = leftward
      ? Math.max(-0.4 + width, x(index) - 0.16) - x(index)
      : Math.min(UNIT + 0.4 - width, x(index) + 0.16) - x(index);
    return (
    <DragHandle
      label={`Move endpoint ${name}`}
      valueText={fractionLabel(ENDPOINTS[index])}
      x={x(index)}
      y={HANDLE_Y}
      onMove={(pointerX) => setIndex(nearestEndpoint(pointerX / UNIT, other))}
      onKeyNudge={(dx, dy) => setIndex(shiftEndpoint(index, (dx !== 0 ? dx : -dy) > 0 ? 1 : -1, other))}
    >
      <line y1={0} y2={-HANDLE_Y} className="stroke-primary" strokeWidth="1.6" vectorEffect="non-scaling-stroke" />
      <circle r="0.11" className="fill-background stroke-primary" strokeWidth="2.2" vectorEffect="non-scaling-stroke" />
      <SvgLabel x={labelX} y={0.07} text={text} scale={textScale} anchor={leftward ? 'end' : 'start'} />
    </DragHandle>
    );
  };

  return (
    <InstrumentFrame caption={caption} onReset={reset}>
      <FigureBar onReset={reset}>
        <InstrumentLegend>
          <span className="flex items-center gap-1.5">
            <span className="h-2 w-2 rounded-full bg-primary" />
            Endpoints
          </span>
          <span className="flex items-center gap-1.5">
            <span className="w-4 border-t-2 border-dashed border-primary" />
            Equal halves
          </span>
          <span className="flex items-center gap-1.5">
            <span className="h-2 w-2 rotate-45 bg-foreground" />
            Midpoint
          </span>
        </InstrumentLegend>
      </FigureBar>

      <DraftingStage onKeyReset={reset} className="!h-auto">
        <svg
          viewBox={`-0.45 ${viewTop} ${UNIT + 0.9} ${viewBottom - viewTop}`}
          preserveAspectRatio="xMidYMid meet"
          role="group"
          aria-label="Number line from 0 to 1 with two movable endpoints and their midpoint"
          className="block h-auto w-full select-none"
        >
          <line x1={0} x2={UNIT} y1={0} y2={0} className="stroke-foreground" strokeWidth="1.5" vectorEffect="non-scaling-stroke" />
          <g aria-hidden="true">
            {ENDPOINTS.map((point, index) => (
              <line
                key={fractionLabel(point)}
                x1={x(index)}
                x2={x(index)}
                y1={-0.06}
                y2={0.06}
                className="stroke-foreground/55"
                strokeWidth="1.1"
                vectorEffect="non-scaling-stroke"
              />
            ))}
            {[0, 1].map((value) => (
              <g key={value}>
                <line x1={value * UNIT} x2={value * UNIT} y1={-0.13} y2={0.13} className="stroke-foreground" strokeWidth="1.8" vectorEffect="non-scaling-stroke" />
                <SvgLabel x={value * UNIT} y={0.22 + 0.18 * textScale} text={String(value)} scale={textScale} />
              </g>
            ))}
            <path d={halfArc(lowX, midX, true)} fill="none" className="stroke-primary" strokeWidth="2" strokeDasharray="4 3" vectorEffect="non-scaling-stroke" />
            <path d={halfArc(midX, highX, true)} fill="none" className="stroke-primary" strokeWidth="2" strokeDasharray="4 3" vectorEffect="non-scaling-stroke" />
            <rect
              x={midX - 0.07}
              y={-0.07}
              width={0.14}
              height={0.14}
              transform={`rotate(45 ${midX} 0)`}
              className="fill-foreground stroke-background"
              strokeWidth="1.2"
              vectorEffect="non-scaling-stroke"
            />
            <SvgLabel x={midX} y={0.5 + 0.2 * textScale} text={fractionLabel(midpoint)} scale={textScale} />
          </g>
          {handle(first, second, setFirst, 'a')}
          {handle(second, first, setSecond, 'b')}
        </svg>
      </DraftingStage>

      <InstrumentHint>
        Drag a or b along the line; each rests on the nearest mark. Arrow keys move the selected endpoint to the next mark.
      </InstrumentHint>

      <InstrumentReadout
        summary={`a = ${fractionLabel(ENDPOINTS[first])}, b = ${fractionLabel(ENDPOINTS[second])}`}
        verdict={`Midpoint ${fractionLabel(midpoint)}`}
        explanation={`${between}${offGrid}`}
      >
        <span className="text-muted-foreground">Marks: denominators up to {LARGEST_MARKED_DENOMINATOR}</span>
      </InstrumentReadout>
    </InstrumentFrame>
  );
}
