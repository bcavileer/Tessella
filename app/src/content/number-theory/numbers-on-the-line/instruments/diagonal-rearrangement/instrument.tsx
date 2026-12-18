import { useState } from 'react';
import { DIAGONAL_SQUARE, arrangement, settle } from './model';
import type { Vertex } from './model';
import { FigureBar, useNarrowStage } from '../figure-parts';
import { DraftingStage } from '@/instrument-kit/drafting-stage';
import {
  InstrumentFrame,
  InstrumentHint,
  InstrumentLegend,
  InstrumentReadout,
  InstrumentScrubber,
} from '@/instrument-kit/instrument-chrome';

const STEPS = 100;
// Regions left uncovered at the start: the two unit squares off the diagonal.
const START_GAPS: readonly (readonly Vertex[])[] = [
  [[1, 0], [2, 0], [2, 1], [1, 1]],
  [[0, 1], [1, 1], [1, 2], [0, 2]],
];

function points(polygon: readonly Vertex[]): string {
  // Grid y points up; SVG y points down.
  return polygon.map(([x, y]) => `${x},${2 - y}`).join(' ');
}

function describe(progress: number): { verdict: string; explanation: string } {
  if (progress === 0) {
    return {
      verdict: 'Uncovered area 2',
      explanation: 'Two unit squares, each cut along its diagonal, give four triangles of area ½. They cover 2 of the 4 square units in the 2-by-2 square, leaving 4 − 2 = 2 uncovered.',
    };
  }
  if (progress === STEPS) {
    return {
      verdict: 'Square on the diagonal: area 2',
      explanation: 'The same four triangles now fill the corners. What they leave uncovered is a square whose sides are the diagonals, and its area is still 4 − 4 × ½ = 2.',
    };
  }
  return {
    verdict: 'Moving',
    explanation: 'Each triangle turns and slides without changing shape. Release the slider to settle on the nearer arrangement.',
  };
}

export function DiagonalRearrangement({ caption }: { caption: string }) {
  const [progress, setProgress] = useState(0);
  const narrow = useNarrowStage();
  const reset = () => setProgress(0);
  const triangles = arrangement(progress / STEPS);
  const { verdict, explanation } = describe(progress);
  const gaps = progress === 0 ? START_GAPS : progress === STEPS ? [DIAGONAL_SQUARE] : [];

  return (
    <InstrumentFrame caption={caption} onReset={reset}>
      <FigureBar onReset={reset}>
        <InstrumentLegend>
          <span className="flex items-center gap-1.5">
            <span className="h-3 w-3 border border-primary bg-primary/25" />
            Triangle, area ½
          </span>
          <span className="flex items-center gap-1.5">
            <span className="h-3 w-3 border border-dashed border-foreground bg-accent/40" />
            Uncovered
          </span>
        </InstrumentLegend>
      </FigureBar>

      <DraftingStage onKeyReset={reset} className="!h-auto">
        <svg
          viewBox="-0.4 -0.4 2.8 2.8"
          preserveAspectRatio="xMidYMid meet"
          role="img"
          aria-label={`A 2-by-2 square containing four right triangles. ${verdict}.`}
          className={`mx-auto block h-auto w-full select-none ${narrow ? '' : 'max-w-sm'}`}
        >
          <g className="stroke-foreground/20" strokeWidth="1" aria-hidden="true">
            <line x1={1} x2={1} y1={0} y2={2} vectorEffect="non-scaling-stroke" />
            <line x1={0} x2={2} y1={1} y2={1} vectorEffect="non-scaling-stroke" />
          </g>
          {gaps.map((gap, index) => (
            <polygon
              key={index}
              points={points(gap)}
              className="fill-accent/40 stroke-foreground"
              strokeDasharray="4 3"
              strokeWidth="1.4"
              vectorEffect="non-scaling-stroke"
            />
          ))}
          {triangles.map((triangle, index) => (
            <polygon
              key={index}
              points={points(triangle)}
              className="fill-primary/25 stroke-primary"
              strokeWidth="1.8"
              strokeLinejoin="round"
              vectorEffect="non-scaling-stroke"
            />
          ))}
          <rect x={0} y={0} width={2} height={2} fill="none" className="stroke-foreground" strokeWidth="1.8" vectorEffect="non-scaling-stroke" />
        </svg>
      </DraftingStage>

      <div className="border-t border-border/60 px-4 py-2.5 text-xs">
        <InstrumentScrubber
          label="Rearrange"
          value={progress}
          min={0}
          max={STEPS}
          onChange={setProgress}
          onRelease={() => setProgress((current) => settle(current / STEPS) * STEPS)}
          format={(value) => `${value}%`}
        />
      </div>

      <InstrumentHint>
        Drag the slider to move the triangles from two cut unit squares into the corners of the 2-by-2 square. Home and End jump to either arrangement.
      </InstrumentHint>

      <InstrumentReadout summary="Outer square: area 4" verdict={verdict} explanation={explanation}>
        <span className="text-muted-foreground">Four triangles: area 4 × ½ = 2</span>
      </InstrumentReadout>
    </InstrumentFrame>
  );
}
