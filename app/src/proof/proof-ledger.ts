import ledger from './lean-headline-theorems.json';

export type ProofAssurance = 'exactModel' | 'runtimeCorrespondence';

export interface HeadlineTheorem {
  readonly name: string;
  readonly module: string;
  readonly path: string;
  readonly assurance: ProofAssurance;
}

export interface HeadlineTheoremGroup {
  readonly namespace: string;
  readonly module: string;
  readonly path: string;
  readonly theorems: readonly HeadlineTheorem[];
}

function parseAssurance(value: string): ProofAssurance {
  if (value === 'exactModel' || value === 'runtimeCorrespondence') return value;
  throw new Error(`Unknown headline theorem assurance tier: ${value}`);
}

export const HEADLINE_THEOREMS: readonly HeadlineTheorem[] = ledger.theorems.map((theorem) => ({
  ...theorem,
  assurance: parseAssurance(theorem.assurance),
}));

export function filterHeadlineTheorems(
  theorems: readonly HeadlineTheorem[],
  query: string,
): readonly HeadlineTheorem[] {
  const words = query.trim().toLowerCase().split(/\s+/).filter(Boolean);
  if (words.length === 0) return theorems;
  return theorems.filter(({ name, module, path, assurance }) => {
    const haystack = `${name} ${module} ${path} ${assurance}`.toLowerCase();
    return words.every((word) => haystack.includes(word));
  });
}

export function groupHeadlineTheorems(
  theorems: readonly HeadlineTheorem[],
): readonly HeadlineTheoremGroup[] {
  const groups = new Map<string, HeadlineTheorem[]>();
  for (const theorem of theorems) {
    const group = groups.get(theorem.module);
    if (group) group.push(theorem);
    else groups.set(theorem.module, [theorem]);
  }

  return Array.from(groups, ([module, entries]) => {
    const lastDot = module.lastIndexOf('.');
    return {
      namespace: lastDot === -1 ? module : module.slice(0, lastDot),
      module,
      path: entries[0].path,
      theorems: [...entries].sort((a, b) => a.name.localeCompare(b.name)),
    };
  }).sort((a, b) => a.module.localeCompare(b.module));
}
