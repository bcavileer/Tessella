import { useEffect, useState } from 'react';
import {
  LINE_END,
  MAX_PIECES,
  exactFlag,
  flagLabel,
  flagValue,
  nearestMark,
  nudgeStep,
  readStep,
  settleFlag,
  settleStep,
  shiftFlag,
  shiftPieces,
  snapFlag,
  stepLength,
  stretchStep,
} from './model';
import type { Flag, Landing, Reading, Step } from './model';
import { DragHandle } from '@/instrument-kit/motion-overlay';
import { DraftingStage, SvgTag } from '@/instrument-kit/drafting-stage';
import {
  InstrumentFrame,
  InstrumentHint,
  InstrumentLegend,
  InstrumentReadout,
} from '@/instrument-kit/instrument-chrome';

// Drawing units per unit of the number line.
const UNIT = 2.4;
const LEFT = -0.5;
const WIDTH = LINE_END * UNIT + 1;
const STRETCH_Y = 0.68;
const FINE_NUDGE = 0.01;
const TAG_CHARACTER = 0.083;

const INITIAL_STEP: Step = { kind: 'loose', length: 0.3 };
const INITIAL_FLAG: Flag = exactFlag(3, 4);

function useNarrowStage(): boolean {
  const [narrow, setNarrow] = useState(false);
  useEffect(() => {
    if (typeof window.matchMedia !== 'function') return;
    const query = window.matchMedia('(max-width: 480px)');
    const update = () => setNarrow(query.matches);
    update();
    query.addEventListener('change', update);
    return () => query.removeEventListener('change', update);
  }, []);
  return narrow;
}

function countSteps(count: number): string {
  return `${count} ${count === 1 ? 'step' : 'steps'}`;
}

function describeMiss(landing: Landing, target: string): string {
  if (landing.kind === 'lands') return '';
  if (landing.short === 0) return `the first step already overshoots ${target}`;
  const verb = landing.short === 1 ? 'falls' : 'fall';
  return `${countSteps(landing.short)} ${verb} short of ${target} and ${landing.short + 1} overshoot`;
}

function describeReading(reading: Reading): { verdict: string; explanation: string } {
  if (reading.unit.kind !== 'lands') {
    const miss = describeMiss(reading.unit, '1');
    return {
      verdict: 'Step misses 1',
      explanation: `${miss.charAt(0).toUpperCase()}${miss.slice(1)}. A step has to land on 1 before it can measure the flag.`,
    };
  }
  const unitSteps = reading.unit.steps;
  const reachesUnit = `${countSteps(unitSteps)} ${unitSteps === 1 ? 'lands' : 'land'} on 1`;
  if (!reading.name) {
    return {
      verdict: 'Step misses the flag',
      explanation: `${reachesUnit}, but ${describeMiss(reading.flag, 'the flag')}.`,
    };
  }
  const { steps, pieces, simplest } = reading.name;
  const counted = `${steps}/${pieces}`;
  const same = counted === flagLabel(simplest) ? '' : `, the same point as ${flagLabel(simplest)}`;
  return {
    verdict: 'Lands on both',
    explanation: `${reachesUnit} and ${steps} ${steps === 1 ? 'lands' : 'land'} on the flag, so the flag is ${counted}${same}.`,
  };
}

function hopPath(from: number, to: number): string {
  const radius = (to - from) / 2;
  return `M${from} 0 A${radius} ${Math.min(radius, 0.3)} 0 0 1 ${to} 0`;
}

function Tag({ x, y, text, accent, scale }: {
  x: number;
  y: number;
  text: string;
  accent: boolean;
  scale: number;
}) {
  const width = text.length * TAG_CHARACTER + 0.16;
  const half = (width * scale) / 2;
  const centre = Math.max(LEFT + half + 0.03, Math.min(LEFT + WIDTH - half - 0.03, x));
  return (
    <g transform={`translate(${centre} ${y}) scale(${scale})`}>
      <SvgTag x={0} y={0} text={text} width={width} accent={accent} />
    </g>
  );
}

export function CommonStep({ caption }: { caption: string }) {
  const [step, setStep] = useState<Step>(INITIAL_STEP);
  const [flag, setFlag] = useState<Flag>(INITIAL_FLAG);
  const [heldMark, setHeldMark] = useState<number | null>(null);
  const narrow = useNarrowStage();
  const textScale = narrow ? 1.6 : 1;

  const reset = () => {
    setStep(INITIAL_STEP);
    setFlag(INITIAL_FLAG);
    setHeldMark(null);
  };

  const length = stepLength(step);
  const hopCount = step.kind === 'fits' ? LINE_END * step.pieces : Math.floor(LINE_END / length + 1e-9);
  const markX = (index: number) => index * length * UNIT;
  const reading = readStep(step, flag);
  const { verdict, explanation } = describeReading(reading);
  const unitLands = reading.unit.kind === 'lands';
  const flagX = flagValue(flag) * UNIT;
  const stretchMark = heldMark ?? nearestMark(step);
  const stretchX = markX(stretchMark);

  const jumped = Array.from(new Set([
    reading.unit.kind === 'straddles' ? reading.unit.short : undefined,
    unitLands && reading.flag.kind === 'straddles' ? reading.flag.short : undefined,
  ])).filter((index): index is number => index !== undefined && index < hopCount);

  const unitTag = reading.unit.kind === 'lands' ? countSteps(reading.unit.steps) : 'missed';
  const flagTag = !unitLands
    ? 'Flag'
    : reading.flag.kind === 'lands' && reading.name
      ? `Flag: ${countSteps(reading.flag.steps)}`
      : 'Flag: missed';
  const stepSummary = step.kind === 'fits'
    ? `${countSteps(step.pieces)} to reach 1`
    : 'No whole number of steps reaches 1';
  const flagSummary = reading.name
    ? `Flag = ${reading.name.steps}/${reading.name.pieces}`
    : 'Flag not named by this step';

  const direction = (dx: number, dy: number): 1 | -1 => ((dx !== 0 ? dx : -dy) > 0 ? 1 : -1);
  // On a narrow stage the tags are drawn larger, so the flag stands taller to clear the tag at 1.
  const flagTop = narrow ? -1.25 : -1;
  const viewTop = flagTop - 0.26 - 0.31 * textScale;
  const viewHeight = (narrow ? 1.34 : 1.16) - viewTop;

  return (
    <InstrumentFrame caption={caption} onReset={reset}>
      <div className="flex flex-wrap items-center justify-between gap-x-6 gap-y-2 border-b border-border px-4 py-2.5 text-xs">
        <InstrumentLegend>
          <span className="flex items-center gap-1.5">
            <span className="w-4 border-t-2 border-primary" />
            The step
          </span>
          <span className="flex items-center gap-1.5">
            <span className="w-4 border-t-2 border-destructive" />
            Jumps over
          </span>
          <span className="flex items-center gap-1.5">
            <span className="h-2 w-2 rounded-full bg-primary" />
            Lands
          </span>
        </InstrumentLegend>
        <button
          type="button"
          onClick={reset}
          className="rounded border border-border bg-background px-2.5 py-1 font-mono text-xs text-foreground hover:border-primary/60 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
        >
          Reset
        </button>
      </div>

      <DraftingStage onKeyReset={reset} className="!h-auto">
        <svg
          viewBox={`${LEFT} ${viewTop} ${WIDTH} ${viewHeight}`}
          preserveAspectRatio="xMidYMid meet"
          role="group"
          aria-label="Number line from 0 to 2 with a row of equal steps laid from 0 and a movable flag"
          className="block h-auto w-full select-none"
        >
          <line
            x1={0}
            x2={LINE_END * UNIT}
            y1={0}
            y2={0}
            className="stroke-foreground"
            strokeWidth="1.5"
            vectorEffect="non-scaling-stroke"
          />

          <g fill="none" aria-hidden="true">
            {Array.from({ length: hopCount }, (_, index) => (
              <path
                key={index}
                d={hopPath(markX(index), markX(index + 1))}
                className={index === 0 ? 'stroke-primary' : 'stroke-foreground/45'}
                strokeWidth={index === 0 ? 2.6 : 1.3}
                vectorEffect="non-scaling-stroke"
              />
            ))}
            {jumped.map((index) => (
              <path
                key={`jumped-${index}`}
                d={hopPath(markX(index), markX(index + 1))}
                className="stroke-destructive"
                strokeWidth="2.6"
                vectorEffect="non-scaling-stroke"
              />
            ))}
            {Array.from({ length: hopCount + 1 }, (_, index) => (
              <line
                key={`mark-${index}`}
                x1={markX(index)}
                x2={markX(index)}
                y1={-0.06}
                y2={0.06}
                className="stroke-foreground/70"
                strokeWidth="1.2"
                vectorEffect="non-scaling-stroke"
              />
            ))}
          </g>

          <g aria-hidden="true">
            <line
              x1={stretchX}
              x2={stretchX}
              y1={0}
              y2={STRETCH_Y}
              className="stroke-primary/60"
              strokeDasharray="3 3"
              strokeWidth="1.3"
              vectorEffect="non-scaling-stroke"
            />
            {[0, 1, 2].map((value) => (
              <g key={value}>
                <line
                  x1={value * UNIT}
                  x2={value * UNIT}
                  y1={-0.13}
                  y2={0.13}
                  className="stroke-foreground"
                  strokeWidth="1.8"
                  vectorEffect="non-scaling-stroke"
                />
                <text
                  x={value * UNIT}
                  y={0.2 + 0.18 * textScale}
                  textAnchor="middle"
                  fontSize={0.2 * textScale}
                  strokeWidth={0.07 * textScale}
                  className="fill-foreground stroke-background font-mono [paint-order:stroke]"
                >
                  {value}
                </text>
              </g>
            ))}
            {unitLands && (
              <circle cx={UNIT} cy={0} r="0.075" className="fill-primary stroke-background" strokeWidth="1.5" vectorEffect="non-scaling-stroke" />
            )}
            <line
              x1={flagX}
              x2={flagX}
              y1={0}
              y2={flagTop}
              className="stroke-foreground"
              strokeWidth="1.6"
              vectorEffect="non-scaling-stroke"
            />
            {reading.name && (
              <circle cx={flagX} cy={0} r="0.075" className="fill-primary stroke-background" strokeWidth="1.5" vectorEffect="non-scaling-stroke" />
            )}
            <Tag x={UNIT} y={-0.36 - 0.2 * textScale} text={unitTag} accent={unitLands} scale={textScale} />
            <Tag x={flagX} y={flagTop - 0.14 - 0.2 * textScale} text={flagTag} accent={Boolean(reading.name)} scale={textScale} />
            <Tag x={stretchX} y={STRETCH_Y + 0.12 + 0.2 * textScale} text="Stretch" accent={false} scale={textScale} />
          </g>

          <DragHandle
            label="Move the flag"
            valueText={reading.name ? `${reading.name.steps}/${reading.name.pieces}` : 'not named by this step'}
            x={flagX}
            y={flagTop}
            onMove={(x, _y, released) => {
              const value = x / UNIT;
              setFlag(released ? settleFlag(value, step) : snapFlag(value, step));
            }}
            onKeyNudge={(dx, dy, fine) =>
              setFlag((current) => shiftFlag(
                current.kind === 'exact' ? current : settleFlag(current.value, step),
                step,
                direction(dx, dy),
                fine,
              ))
            }
          >
            <path
              d="M0 -0.02 L0.3 0.09 L0 0.2 Z"
              className={flag.kind === 'exact' ? 'fill-primary stroke-primary' : 'fill-background stroke-primary'}
              strokeWidth="1.6"
              strokeLinejoin="round"
              vectorEffect="non-scaling-stroke"
            />
            <circle r="0.07" className="fill-background stroke-primary" strokeWidth="2" vectorEffect="non-scaling-stroke" />
          </DragHandle>

          <DragHandle
            label="Stretch the row of steps"
            valueText={step.kind === 'fits' ? `${countSteps(step.pieces)} to reach 1` : 'misses 1'}
            x={stretchX}
            y={STRETCH_Y}
            onMove={(x, _y, released) => {
              const position = Math.max(
                stretchMark / MAX_PIECES,
                Math.min(Math.min(stretchMark, LINE_END), x / UNIT),
              );
              setStep(stretchStep(stretchMark, position));
              setHeldMark(released ? null : stretchMark);
            }}
            onKeyNudge={(dx, dy, fine) =>
              setStep((current) => fine
                ? nudgeStep(current, direction(dx, dy) * FINE_NUDGE)
                : shiftPieces(current, direction(dx, dy)))
            }
            onKeySnap={() => setStep(settleStep)}
          >
            <circle r="0.12" className="fill-background stroke-primary" strokeWidth="2.2" vectorEffect="non-scaling-stroke" />
            <circle r="0.045" className="fill-primary" />
          </DragHandle>
        </svg>
      </DraftingStage>

      <InstrumentHint>
        Drag Stretch to lengthen or shorten every step at once; drag the flag to move the point. Arrow keys go to the next fit or mark, Shift makes small moves, and Enter settles the step on the nearest fit.
      </InstrumentHint>

      <InstrumentReadout summary={stepSummary} verdict={verdict} explanation={explanation}>
        <span className={reading.name ? 'font-medium text-primary' : 'text-muted-foreground'}>{flagSummary}</span>
      </InstrumentReadout>
    </InstrumentFrame>
  );
}
