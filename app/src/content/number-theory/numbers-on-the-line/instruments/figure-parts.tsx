import { useEffect, useState } from 'react';
import type { ReactNode } from 'react';

export function useNarrowStage(): boolean {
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

export function ResetButton({ onReset }: { onReset: () => void }) {
  return (
    <button
      type="button"
      onClick={onReset}
      className="rounded border border-border bg-background px-2.5 py-1 font-mono text-xs text-foreground hover:border-primary/60 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
    >
      Reset
    </button>
  );
}

export function FigureBar({ children, onReset }: { children: ReactNode; onReset: () => void }) {
  return (
    <div className="flex flex-wrap items-center justify-between gap-x-6 gap-y-2 border-b border-border px-4 py-2.5 text-xs">
      {children}
      <ResetButton onReset={onReset} />
    </div>
  );
}

export function SvgLabel({ x, y, text, scale, anchor = 'middle', className = 'fill-foreground' }: {
  x: number;
  y: number;
  text: string;
  scale: number;
  anchor?: 'start' | 'middle' | 'end';
  className?: string;
}) {
  return (
    <text
      x={x}
      y={y}
      textAnchor={anchor}
      fontSize={0.2 * scale}
      strokeWidth={0.07 * scale}
      className={`${className} stroke-background font-mono [paint-order:stroke]`}
    >
      {text}
    </text>
  );
}
