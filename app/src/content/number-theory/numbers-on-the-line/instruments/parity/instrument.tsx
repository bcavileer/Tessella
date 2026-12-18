import { useState } from 'react';
import { MAX_COUNT, MIN_COUNT, checkPair } from './model';
import type { ParityCheck } from './model';
import { FigureBar, SvgLabel, useNarrowStage } from '../figure-parts';
import { DraftingStage } from '@/instrument-kit/drafting-stage';
import {
  InstrumentFrame,
  InstrumentHint,
  InstrumentLegend,
  InstrumentReadout,
  InstrumentScrubber,
} from '@/instrument-kit/instrument-chrome';

const INITIAL = { p: 7, q: 5 } as const;
const DOT = 0.22;
const PAIR_GAP = 0.12;
const ROW_LEFT = 0.75;
const BAR_WIDTH = 4;
const LARGEST = 2 * MAX_COUNT * MAX_COUNT;

function DotRow({ y, count, name, scale }: { y: number; count: number; name: string; scale: number }) {
  return (
    <g>
      <SvgLabel x={ROW_LEFT - 0.15} y={y + 0.07} text={`${name} = ${count}`} scale={scale} anchor="end" />
      {Array.from({ length: count }, (_, index) => {
        const unpaired = count % 2 === 1 && index === count - 1;
        return (
          <circle
            key={index}
            cx={ROW_LEFT + index * DOT + Math.floor(index / 2) * PAIR_GAP + DOT / 2}
            cy={y}
            r={DOT * 0.36}
            className={unpaired ? 'fill-destructive' : 'fill-primary'}
          />
        );
      })}
    </g>
  );
}

function Bar({ y, value, name, scale }: { y: number; value: number; name: string; scale: number }) {
  const odd = value % 2 === 1;
  return (
    <g>
      <SvgLabel x={ROW_LEFT - 0.15} y={y + 0.07} text={name} scale={scale} anchor="end" />
      <rect
        x={ROW_LEFT}
        y={y - 0.09}
        width={(value / LARGEST) * BAR_WIDTH}
        height={0.18}
        className={odd ? 'fill-destructive/70' : 'fill-primary/70'}
      />
      <SvgLabel
        x={ROW_LEFT + (value / LARGEST) * BAR_WIDTH + 0.08}
        y={y + 0.07}
        text={`${value} (${odd ? 'odd' : 'even'})`}
        scale={scale}
        anchor="start"
      />
    </g>
  );
}

function argumentSteps({ p, q, outcome }: ParityCheck): { text: string; decides: boolean }[] {
  const steps = [{ text: `2q² = 2 × ${q.square} = ${q.twiceSquare} is even.`, decides: false }];
  if (outcome.kind === 'p-odd') {
    steps.push({ text: `p = ${p.count} is odd, so p² = ${p.square} is odd. An odd number never equals an even one.`, decides: true });
    return steps;
  }
  steps.push({
    text: `p = ${p.count} is even: p = 2k with k = ${outcome.k}, so p² = 4k². Then p² = 2q² would need q² = 2k² = ${outcome.halfSquare}, an even number, so q would have to be even.`,
    decides: false,
  });
  steps.push(outcome.kind === 'q-odd'
    ? { text: `q = ${q.count} is odd, so q² = ${q.square} is odd and cannot equal ${outcome.halfSquare}.`, decides: true }
    : { text: `q = ${q.count} is even too, so ${p.count}/${q.count} is not in lowest terms. A fraction in lowest terms cannot reach this step.`, decides: true });
  return steps;
}

function describe({ p, q, outcome }: ParityCheck): { verdict: string; explanation: string } {
  switch (outcome.kind) {
    case 'p-odd':
      return { verdict: 'p² ≠ 2q²', explanation: `${p.square} is odd and ${q.twiceSquare} is even.` };
    case 'q-odd':
      return { verdict: 'p² ≠ 2q²', explanation: `p is even, so equality would force q to be even, but q = ${q.count} is odd.` };
    case 'both-even':
      return {
        verdict: 'Not in lowest terms',
        explanation: `${p.count}/${q.count} reduces to ${p.count / 2}/${q.count / 2}, and the same steps apply to that pair.`,
      };
  }
}

export function Parity({ caption }: { caption: string }) {
  const [p, setP] = useState<number>(INITIAL.p);
  const [q, setQ] = useState<number>(INITIAL.q);
  const narrow = useNarrowStage();
  const textScale = narrow ? 1.6 : 1;
  const reset = () => {
    setP(INITIAL.p);
    setQ(INITIAL.q);
  };
  const check = checkPair(p, q);
  const { verdict, explanation } = describe(check);
  const steps = argumentSteps(check);

  return (
    <InstrumentFrame caption={caption} onReset={reset}>
      <FigureBar onReset={reset}>
        <InstrumentLegend>
          <span className="flex items-center gap-1.5">
            <span className="h-2 w-2 rounded-full bg-primary" />
            Paired
          </span>
          <span className="flex items-center gap-1.5">
            <span className="h-2 w-2 rounded-full bg-destructive" />
            Left over: odd
          </span>
        </InstrumentLegend>
      </FigureBar>

      <DraftingStage onKeyReset={reset} className="!h-auto">
        <svg
          viewBox="-0.6 -0.1 6.4 2.05"
          preserveAspectRatio="xMidYMid meet"
          role="img"
          aria-label={`p = ${p} and q = ${q} drawn as rows of paired dots, with bars for p² = ${check.p.square} and 2q² = ${check.q.twiceSquare}.`}
          className="block h-auto w-full select-none"
        >
          <DotRow y={0.2} count={p} name="p" scale={textScale} />
          <DotRow y={0.6} count={q} name="q" scale={textScale} />
          <Bar y={1.15} value={check.p.square} name="p²" scale={textScale} />
          <Bar y={1.6} value={check.q.twiceSquare} name="2q²" scale={textScale} />
        </svg>
      </DraftingStage>

      <div className="flex flex-wrap gap-x-6 gap-y-2 border-t border-border/60 px-4 py-2.5 text-xs">
        <InstrumentScrubber label="p" value={p} min={MIN_COUNT} max={MAX_COUNT} onChange={setP} />
        <InstrumentScrubber label="q" value={q} min={MIN_COUNT} max={MAX_COUNT} onChange={setQ} />
      </div>

      <ol className="list-decimal space-y-1 border-t border-border/60 px-4 py-3 pl-9 text-sm" aria-label="Parity argument for this pair">
        {steps.map((step) => (
          <li key={step.text} className={step.decides ? 'font-medium text-foreground' : 'text-muted-foreground'}>
            {step.text}
          </li>
        ))}
      </ol>

      <InstrumentHint>
        Drag p and q to try other pairs. Trying pairs is not the proof: the same steps apply to every fraction p/q in lowest terms.
      </InstrumentHint>

      <InstrumentReadout summary={`p/q = ${p}/${q}`} verdict={verdict} explanation={explanation}>
        <span className="tabular-nums text-foreground">p² = {check.p.square}, 2q² = {check.q.twiceSquare}</span>
      </InstrumentReadout>
    </InstrumentFrame>
  );
}
