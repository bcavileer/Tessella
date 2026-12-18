import { HEADLINE_THEOREMS_DATA } from 'virtual:tessella-proof-data';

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

function asRecord(value: unknown): Record<string, unknown> | undefined {
  return value !== null && typeof value === 'object' && !Array.isArray(value)
    ? value as Record<string, unknown>
    : undefined;
}

function isProofAssurance(value: unknown): value is ProofAssurance {
  return value === 'exactModel' || value === 'runtimeCorrespondence';
}

export function parseHeadlineTheorems(value: unknown): readonly HeadlineTheorem[] {
  const ledger = asRecord(value);
  if (ledger?.schemaVersion !== 1 || !Array.isArray(ledger.theorems) || ledger.theorems.length === 0) {
    throw new Error('The generated headline theorem ledger has an invalid format.');
  }

  const seen = new Set<string>();
  return ledger.theorems.map((value) => {
    const theorem = asRecord(value);
    if (
      theorem === undefined
      || typeof theorem.name !== 'string'
      || theorem.name.length === 0
      || typeof theorem.module !== 'string'
      || !/^Tessella(?:\.[A-Za-z0-9_]+)+$/.test(theorem.module)
      || theorem.path !== `${theorem.module.replaceAll('.', '/')}.lean`
      || !isProofAssurance(theorem.assurance)
    ) {
      throw new Error('The generated headline theorem ledger contains an invalid entry.');
    }
    const key = `${theorem.module}.${theorem.name}`;
    if (seen.has(key)) throw new Error(`The generated headline theorem ledger contains a duplicate: ${key}`);
    seen.add(key);
    return {
      name: theorem.name,
      module: theorem.module,
      path: `${theorem.module.replaceAll('.', '/')}.lean`,
      assurance: theorem.assurance,
    };
  });
}

export const HEADLINE_THEOREMS = parseHeadlineTheorems(HEADLINE_THEOREMS_DATA);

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
