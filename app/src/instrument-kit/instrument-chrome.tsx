import { useId } from 'react';
import type { KeyboardEvent, ReactNode } from 'react';

export function InstrumentFrame({
  caption,
  onReset,
  children,
}: {
  caption: string;
  onReset: () => void;
  children: ReactNode;
}) {
  const handleKeyDown = (event: KeyboardEvent<HTMLElement>) => {
    if (event.key !== 'Escape') return;
    event.preventDefault();
    onReset();
  };
  return (
    <figure
      className="overflow-hidden rounded-lg border border-border bg-card"
      onKeyDown={handleKeyDown}
    >
      <figcaption className="border-b border-border px-4 py-3 font-display text-lg">
        {caption}
      </figcaption>
      {children}
    </figure>
  );
}

export interface InstrumentMode<K extends string> {
  key: K;
  label: string;
}

export function InstrumentToolbar<K extends string>({
  label,
  modes,
  value,
  onChange,
  onReset,
}: {
  label: string;
  modes: readonly InstrumentMode<K>[];
  value: K;
  onChange: (value: K) => void;
  onReset: () => void;
}) {
  const radioName = useId();
  return (
    <div className="flex flex-wrap items-center justify-between gap-2 border-b border-border px-4 py-2.5 text-sm">
      <fieldset className="flex items-center gap-1" aria-label={label}>
        <legend className="sr-only">{label}</legend>
        {modes.map(({ key, label: modeLabel }) => (
          <label
            key={key}
            className={`cursor-pointer rounded border px-3 py-1 font-mono text-xs uppercase tracking-wider transition-colors focus-within:outline focus-within:outline-2 focus-within:outline-ring ${
              value === key
                ? 'border-primary bg-primary text-primary-foreground'
                : 'border-border bg-background text-foreground hover:border-primary/60'
            }`}
          >
            <input
              type="radio"
              name={radioName}
              value={key}
              checked={value === key}
              onChange={() => onChange(key)}
              className="sr-only"
            />
            {modeLabel}
          </label>
        ))}
      </fieldset>
      <button
        type="button"
        onClick={onReset}
        className="rounded border border-border bg-background px-2.5 py-1 font-mono text-xs text-foreground hover:border-primary/60 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
      >
        Reset
      </button>
    </div>
  );
}

export function InstrumentScrubber({
  label,
  value,
  min,
  max,
  step = 1,
  onChange,
  onRelease,
  format = String,
  className = '',
}: {
  label: string;
  value: number;
  min: number;
  max: number;
  step?: number;
  onChange: (value: number) => void;
  onRelease?: () => void;
  format?: (value: number) => string;
  className?: string;
}) {
  return (
    <label className={`flex min-w-[12rem] flex-1 items-center gap-3 sm:max-w-xs ${className}`}>
      <span className="shrink-0 font-mono text-foreground">{label}</span>
      <input
        type="range"
        min={min}
        max={max}
        step={step}
        value={value}
        aria-label={label}
        aria-valuetext={format(value)}
        onChange={(event) => onChange(event.currentTarget.valueAsNumber)}
        onPointerUp={onRelease}
        className="h-7 w-full cursor-ew-resize accent-primary"
      />
      <span className="w-12 shrink-0 text-right font-mono tabular-nums text-foreground">
        {format(value)}
      </span>
    </label>
  );
}

export function InstrumentLegend({ children }: { children: ReactNode }) {
  return (
    <div className="flex flex-wrap items-center gap-x-4 gap-y-1.5 font-mono text-xs text-muted-foreground">
      {children}
    </div>
  );
}

export function InstrumentHint({ children }: { children: ReactNode }) {
  return <p className="border-t border-border/60 bg-muted/25 px-4 py-1.5 text-xs text-muted-foreground">{children}</p>;
}

export function InstrumentReadout({
  summary,
  children,
  verdict,
  explanation,
}: {
  summary: string;
  children: ReactNode;
  verdict: string;
  explanation: string;
}) {
  return (
    <div className="space-y-2 border-t border-border px-4 py-3 text-sm">
      <div className="flex flex-wrap items-center gap-x-5 gap-y-1 font-mono text-xs">
        <span className="text-foreground tabular-nums">{summary}</span>
        {children}
      </div>
      <p role="status" className="text-sm">
        <strong className="font-mono">{verdict}</strong>
        <span className="text-muted-foreground"> — {explanation}</span>
      </p>
    </div>
  );
}
