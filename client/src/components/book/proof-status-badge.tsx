import { CircleCheck, CircleHelp, CircleMinus } from 'lucide-react';

type ProofStatus = 'proved' | 'partial' | 'open';

const labels: Record<ProofStatus, string> = {
  proved: 'Proved',
  partial: 'Partial',
  open: 'Open',
};

export function ProofStatusBadge({ status }: { status: ProofStatus }) {
  const Icon = status === 'proved' ? CircleCheck : status === 'partial' ? CircleMinus : CircleHelp;

  return (
    <span className="inline-flex items-center gap-1.5 rounded-full border border-border px-2.5 py-1 text-xs font-medium text-foreground">
      <Icon aria-hidden="true" className="h-4 w-4" />
      {labels[status]}
    </span>
  );
}
