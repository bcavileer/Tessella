import { NumberLineStage } from '@/instrument-kit/number-line-stage';
import type { IrrationalTarget } from '@/instrument-kit/number-line-model';

const irrationalTargets: readonly IrrationalTarget[] = [
  { kind: 'irrational', id: 'sqrt2', label: '√2', value: Math.SQRT2 },
  { kind: 'irrational', id: 'phi', label: 'φ', value: (1 + Math.sqrt(5)) / 2 },
];

export function NumberLinePilot({ caption }: { caption: string }) {
  return (
    <NumberLineStage
      caption={caption}
      targets={irrationalTargets}
      initialCenter={1.5}
      initialPixelsPerUnit={240}
    />
  );
}
