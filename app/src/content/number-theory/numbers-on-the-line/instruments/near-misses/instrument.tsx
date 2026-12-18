import { useId, useState } from 'react';
import { APPROXIMATIONS, cornerGap, readApproximation } from './model';
import { FigureBar, SvgLabel, useNarrowStage } from '../figure-parts';
import { DraftingStage } from '@/instrument-kit/drafting-stage';
import {
  InstrumentFrame,
  InstrumentHint,
  InstrumentLegend,
  InstrumentReadout,
  InstrumentScrubber,
} from '@/instrument-kit/instrument-chrome';

const INITIAL = 2;
const MAX_TICKS = 70;
const INSET_SIZE = 2;
const SHOWN_GAP = 0.4;
// The inset sits beside the main square, magnifying the diamond's top corner.
const INSET = { left: 2.5, top: 0 } as const;

type Point = readonly [number, number];

function points(polygon: readonly Point[]): string {
  // Grid y points up; SVG y points down.
  return polygon.map(([x, y]) => `${x},${2 - y}`).join(' ');
}

function tilted(radius: number): Point[] {
  return [[1, 1 - radius], [1 + radius, 1], [1, 1 + radius], [1 - radius, 1]];
}

function chevron(apexX: number, apexY: number): string {
  const arm = INSET_SIZE;
  return `M${apexX - arm} ${apexY + arm} L${apexX} ${apexY} L${apexX + arm} ${apexY + arm}`;
}

function magnification(zoom: number): string {
  return Number(zoom.toPrecision(2)).toLocaleString('en-US');
}

export function NearMisses({ caption }: { caption: string }) {
  const [index, setIndex] = useState(INITIAL);
  const clipId = `near-misses-${useId().replace(/[^\w-]/g, '')}`;
  const narrow = useNarrowStage();
  const textScale = narrow ? 1.1 : 0.7;
  const inset = INSET;
  const apexX = inset.left + INSET_SIZE / 2;
  const apexY = inset.top + 0.85;
  const reset = () => setIndex(INITIAL);
  const reading = readApproximation(index);
  const { p, q, square, diagonalSquare, difference, next } = reading;
  const gap = cornerGap(reading);
  const zoom = SHOWN_GAP / Math.abs(gap);
  const candidateApex = apexY - Math.sign(gap) * SHOWN_GAP;
  const short = difference < 0;

  const verdict = short ? 'Short by one small square' : 'Over by one small square';
  const explanation = `With steps of 1/${q}, the square on ${p} steps has area ${p}² = ${square} small squares, and the square on the diagonal has area 2 × ${q}² = ${diagonalSquare}. They differ by ${short ? '−1' : '+1'}. A small square is 1/${q * q} of the unit square, so the miss shrinks as q grows, but it never reaches zero.`;

  return (
    <InstrumentFrame caption={caption} onReset={reset}>
      <FigureBar onReset={reset}>
        <InstrumentLegend>
          <span className="flex items-center gap-1.5">
            <span className="w-4 border-t-2 border-foreground" />
            Square on the diagonal
          </span>
          <span className="flex items-center gap-1.5">
            <span className="w-4 border-t-2 border-primary" />
            Square on p/q
          </span>
        </InstrumentLegend>
      </FigureBar>

      <DraftingStage onKeyReset={reset} className="!h-auto">
        <svg
          viewBox="-0.15 -0.2 4.8 2.75"
          preserveAspectRatio="xMidYMid meet"
          role="img"
          aria-label={`The square on the diagonal and a square with side ${p}/${q}, with one corner magnified. ${verdict}.`}
          className="block h-auto w-full select-none"
        >
          <defs>
            <clipPath id={clipId}>
              <rect x={inset.left} y={inset.top} width={INSET_SIZE} height={INSET_SIZE} />
            </clipPath>
          </defs>
          <g aria-hidden="true">
            <rect x={0} y={0} width={2} height={2} fill="none" className="stroke-foreground/25" strokeWidth="1" vectorEffect="non-scaling-stroke" />
            <line x1={1} x2={1} y1={0} y2={2} className="stroke-foreground/20" strokeWidth="1" vectorEffect="non-scaling-stroke" />
            <line x1={0} x2={2} y1={1} y2={1} className="stroke-foreground/20" strokeWidth="1" vectorEffect="non-scaling-stroke" />
            {q <= MAX_TICKS && Array.from({ length: q + 1 }, (_, tick) => (
              <line
                key={tick}
                x1={tick / q}
                x2={tick / q}
                y1={2}
                y2={2.07}
                className="stroke-foreground/60"
                strokeWidth="1"
                vectorEffect="non-scaling-stroke"
              />
            ))}
            <polygon points={points(tilted(1))} className="fill-accent/30 stroke-foreground" strokeWidth="1.8" vectorEffect="non-scaling-stroke" />
            <polygon points={points(tilted(p / q / Math.SQRT2))} fill="none" className="stroke-primary" strokeWidth="1.8" strokeDasharray="5 3" vectorEffect="non-scaling-stroke" />
            <rect
              x={1 - 0.12}
              y={-0.12}
              width={0.24}
              height={0.24}
              fill="none"
              className="stroke-destructive"
              strokeWidth="1.4"
              vectorEffect="non-scaling-stroke"
            />
            <line x1={1.12} y1={0} x2={inset.left} y2={0.2} className="stroke-destructive/60" strokeWidth="1" vectorEffect="non-scaling-stroke" />

            <rect x={inset.left} y={inset.top} width={INSET_SIZE} height={INSET_SIZE} className="fill-background stroke-destructive" strokeWidth="1.4" vectorEffect="non-scaling-stroke" />
            <g clipPath={`url(#${clipId})`}>
              <path d={chevron(apexX, apexY)} fill="none" className="stroke-foreground" strokeWidth="2.2" vectorEffect="non-scaling-stroke" />
              <path d={chevron(apexX, candidateApex)} fill="none" className="stroke-primary" strokeWidth="2.2" strokeDasharray="5 3" vectorEffect="non-scaling-stroke" />
            </g>
            <SvgLabel
              x={inset.left + INSET_SIZE / 2}
              y={inset.top + 0.1 + 0.16 * textScale}
              text={short ? 'falls short' : 'goes over'}
              scale={textScale}
              className="fill-primary"
            />
            <SvgLabel
              x={inset.left + INSET_SIZE}
              y={inset.top + INSET_SIZE + 0.12 + 0.16 * textScale}
              text={`×${magnification(zoom)}`}
              scale={textScale}
              anchor="end"
              className="fill-destructive"
            />
            {q <= MAX_TICKS && <SvgLabel x={0} y={2.12 + 0.16 * textScale} text={`steps of 1/${q}`} scale={textScale} anchor="start" />}
          </g>
        </svg>
      </DraftingStage>

      <div className="border-t border-border/60 px-4 py-2.5 text-xs">
        <InstrumentScrubber
          label="Approximation"
          value={index}
          min={0}
          max={APPROXIMATIONS.length - 1}
          onChange={setIndex}
          format={(value) => `${APPROXIMATIONS[value].p}/${APPROXIMATIONS[value].q}`}
        />
      </div>

      <InstrumentHint>
        Drag the slider through the approximations. The inset magnifies the top corner so the miss stays visible as it shrinks.
      </InstrumentHint>

      <InstrumentReadout summary={`p/q = ${p}/${q}`} verdict={verdict} explanation={explanation}>
        <span className="tabular-nums text-foreground">p² − 2q² = {difference > 0 ? `+${difference}` : `−${-difference}`}</span>
        {next && <span className="text-muted-foreground">Next: ({p} + 2 × {q}, {p} + {q}) = ({next.p}, {next.q})</span>}
      </InstrumentReadout>
    </InstrumentFrame>
  );
}
