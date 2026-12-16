import { SHARED_PATHS } from '@/catalog/routes';
import { chapterFromPath, instrumentFromPath } from '@/catalog/lookup';
import sourceManifest from './lean-source-modules.json';

export interface LeanSourceSegment {
  text: string;
  className?: string | null;
  hoverId?: number | null;
  tacticId?: number | null;
}

export interface LeanSourceDeclaration {
  name: string;
  startLine: number;
  endLine: number;
}

export interface LeanSourceHover {
  kind: string;
  name?: string | null;
  signature?: string | null;
  docs?: string | null;
}

export interface LeanSourceHypothesis {
  names: string[];
  type: string;
}

export interface LeanSourceGoal {
  name?: string | null;
  goalPrefix: string;
  hypotheses: LeanSourceHypothesis[];
  conclusion: string;
}

export interface LeanSourceTactic {
  goals: LeanSourceGoal[];
}

export interface LeanSourceDocument {
  schemaVersion: 1;
  module: string;
  path: string;
  segments: LeanSourceSegment[];
  declarations: LeanSourceDeclaration[];
  hovers?: LeanSourceHover[];
  tacticsCount?: number;
}

export interface LeanSourceTacticsDocument {
  schemaVersion: 1;
  module: string;
  tactics: LeanSourceTactic[];
}

export interface LeanSourceModule {
  readonly name: string;
  readonly path: string;
}

export interface LeanModuleGroup {
  readonly namespace: string;
  readonly modules: readonly LeanSourceModule[];
}

export const LEAN_SOURCE_MODULES: readonly LeanSourceModule[] = sourceManifest.modules;
export const CHAPTER_PROOF_ANCHOR = 'proof-boundary';

export function leanModuleShortName(name: string): string {
  const lastDot = name.lastIndexOf('.');
  return lastDot === -1 ? name : name.slice(lastDot + 1);
}

export function filterLeanModules(
  modules: readonly LeanSourceModule[],
  query: string,
): readonly LeanSourceModule[] {
  const words = query.trim().toLowerCase().split(/\s+/).filter(Boolean);
  if (words.length === 0) return modules;
  return modules.filter(({ name, path }) => {
    const haystack = `${name} ${path}`.toLowerCase();
    return words.every((word) => haystack.includes(word));
  });
}

export function groupLeanModules(modules: readonly LeanSourceModule[]): readonly LeanModuleGroup[] {
  const byNamespace = new Map<string, LeanSourceModule[]>();
  for (const module of modules) {
    const lastDot = module.name.lastIndexOf('.');
    const namespace = lastDot === -1 ? module.name : module.name.slice(0, lastDot);
    const list = byNamespace.get(namespace);
    if (list) list.push(module);
    else byNamespace.set(namespace, [module]);
  }
  return Array.from(byNamespace.entries())
    .sort(([a], [b]) => a.localeCompare(b))
    .map(([namespace, items]) => ({
      namespace,
      modules: [...items].sort((a, b) =>
        leanModuleShortName(a.name).localeCompare(leanModuleShortName(b.name))),
    }));
}

const TOKEN_CLASSES = new Set([
  'keyword',
  'delimiter',
  'constant',
  'variable',
  'wildcard',
  'string',
  'number',
  'option',
  'comment',
  'type',
  'module',
  'typed',
  'operator',
  'bracket',
  'separator',
  'unknown',
]);

function asRecord(value: unknown): Record<string, unknown> | undefined {
  return value !== null && typeof value === 'object' && !Array.isArray(value)
    ? value as Record<string, unknown>
    : undefined;
}

function isOptionalIndex(value: unknown, limit: number): value is number | null | undefined {
  return value === undefined
    || value === null
    || (typeof value === 'number' && Number.isSafeInteger(value) && value >= 0 && value < limit);
}

function isOptionalString(value: unknown): value is string | null | undefined {
  return value === undefined || value === null || typeof value === 'string';
}

function isLeanSourceHover(value: unknown): value is LeanSourceHover {
  const hover = asRecord(value);
  return hover !== undefined
    && typeof hover.kind === 'string'
    && isOptionalString(hover.name)
    && isOptionalString(hover.signature)
    && isOptionalString(hover.docs);
}

function isLeanSourceHypothesis(value: unknown): value is LeanSourceHypothesis {
  const hyp = asRecord(value);
  return hyp !== undefined
    && Array.isArray(hyp.names)
    && hyp.names.every((n) => typeof n === 'string')
    && typeof hyp.type === 'string';
}

function isLeanSourceGoal(value: unknown): value is LeanSourceGoal {
  const goal = asRecord(value);
  return goal !== undefined
    && isOptionalString(goal.name)
    && typeof goal.goalPrefix === 'string'
    && Array.isArray(goal.hypotheses)
    && goal.hypotheses.every(isLeanSourceHypothesis)
    && typeof goal.conclusion === 'string';
}

function isLeanSourceTactic(value: unknown): value is LeanSourceTactic {
  const tactic = asRecord(value);
  return tactic !== undefined
    && Array.isArray(tactic.goals)
    && tactic.goals.every(isLeanSourceGoal);
}

function isLeanSourceSegment(
  value: unknown,
  hoverCount: number,
  tacticCount: number,
): value is LeanSourceSegment {
  const segment = asRecord(value);
  return segment !== undefined
    && typeof segment.text === 'string'
    && (segment.className === undefined
      || segment.className === null
      || (typeof segment.className === 'string' && TOKEN_CLASSES.has(segment.className)))
    && isOptionalIndex(segment.hoverId, hoverCount)
    && isOptionalIndex(segment.tacticId, tacticCount);
}

function isLeanSourceDeclaration(value: unknown): value is LeanSourceDeclaration {
  const declaration = asRecord(value);
  return declaration !== undefined
    && typeof declaration.name === 'string'
    && typeof declaration.startLine === 'number'
    && Number.isSafeInteger(declaration.startLine)
    && declaration.startLine > 0
    && typeof declaration.endLine === 'number'
    && Number.isSafeInteger(declaration.endLine)
    && declaration.endLine >= declaration.startLine;
}

export function isLeanSourceDocument(value: unknown, module: string): value is LeanSourceDocument {
  const document = asRecord(value);
  if (!document) return false;
  const hovers = document.hovers === undefined ? [] : document.hovers;
  const tacticsCount = document.tacticsCount === undefined ? 0 : document.tacticsCount;
  if (!Array.isArray(hovers) || !hovers.every(isLeanSourceHover)) return false;
  if (typeof tacticsCount !== 'number' || !Number.isSafeInteger(tacticsCount) || tacticsCount < 0) {
    return false;
  }
  return document.schemaVersion === 1
    && document.module === module
    && typeof document.path === 'string'
    && Array.isArray(document.segments)
    && document.segments.every((seg) => isLeanSourceSegment(seg, hovers.length, tacticsCount))
    && Array.isArray(document.declarations)
    && document.declarations.every(isLeanSourceDeclaration);
}

function isLeanSourceTacticsDocument(
  value: unknown,
  module: string,
): value is LeanSourceTacticsDocument {
  const document = asRecord(value);
  return document !== undefined
    && document.schemaVersion === 1
    && document.module === module
    && Array.isArray(document.tactics)
    && document.tactics.every(isLeanSourceTactic);
}

export function leanSourceHref(path: string, theorem?: string, returnTo?: string): string {
  const source = LEAN_SOURCE_MODULES.find((module) => module.path === path);
  if (!source) throw new Error(`Lean source module is not in the published source manifest: ${path}`);
  const query = new URLSearchParams();
  if (theorem) query.set('theorem', theorem);
  if (returnTo) query.set('returnTo', returnTo);
  const suffix = query.size > 0 ? `?${query}` : '';
  return `/source/${encodeURIComponent(source.name)}${suffix}`;
}

const PROOFS_RETURN = SHARED_PATHS.proof;

function isChapterReturnPath(pathname: string): boolean {
  return chapterFromPath(pathname) !== undefined;
}

function isInstrumentReturnPath(pathname: string): boolean {
  return instrumentFromPath(pathname) !== undefined;
}

export function leanSourceReturnHref(returnTo: string | null): string {
  if (!returnTo) return PROOFS_RETURN;
  try {
    const url = new URL(returnTo, 'https://tessella.invalid');
    if (
      url.origin !== 'https://tessella.invalid'
      || (url.pathname !== PROOFS_RETURN && !isChapterReturnPath(url.pathname) && !isInstrumentReturnPath(url.pathname))
    ) {
      return PROOFS_RETURN;
    }
    return `${url.pathname}${url.search}${url.hash}`;
  } catch {
    return PROOFS_RETURN;
  }
}

export function leanSourceReturnLabel(href: string): string {
  try {
    const { pathname } = new URL(href, 'https://tessella.invalid');
    if (isChapterReturnPath(pathname)) return 'Back to chapter';
    return isInstrumentReturnPath(pathname) ? 'Back to instrument' : 'Back to proofs';
  } catch {
    return 'Back to proofs';
  }
}

export async function loadLeanSource(module: string): Promise<LeanSourceDocument> {
  if (!LEAN_SOURCE_MODULES.some((entry) => entry.name === module)) {
    throw new Error(`Lean source module is not published: ${module}`);
  }
  const response = await fetch(`${import.meta.env.BASE_URL}lean-source/${encodeURIComponent(module)}.json`);
  if (!response.ok) throw new Error(`Could not load Lean source (${response.status} ${response.statusText}).`);
  const value: unknown = await response.json();
  if (!isLeanSourceDocument(value, module)) throw new Error('The generated Lean source data has an invalid format.');
  return value;
}

const tacticsCache = new Map<string, Promise<readonly LeanSourceTactic[]>>();

export function loadLeanTactics(module: string): Promise<readonly LeanSourceTactic[]> {
  if (!LEAN_SOURCE_MODULES.some((entry) => entry.name === module)) {
    return Promise.reject(new Error(`Lean source module is not published: ${module}`));
  }
  const existing = tacticsCache.get(module);
  if (existing) return existing;
  const pending = fetch(`${import.meta.env.BASE_URL}lean-source/${encodeURIComponent(module)}.tactics.json`)
    .then(async (response) => {
      if (!response.ok) {
        throw new Error(`Could not load proof states (${response.status} ${response.statusText}).`);
      }
      const value: unknown = await response.json();
      if (!isLeanSourceTacticsDocument(value, module)) {
        throw new Error('The generated Lean tactic data has an invalid format.');
      }
      return value.tactics;
    })
    .catch((error) => {
      tacticsCache.delete(module);
      throw error;
    });
  tacticsCache.set(module, pending);
  return pending;
}

export function splitLeanSourceLines(segments: readonly LeanSourceSegment[]): LeanSourceSegment[][] {
  const lines: LeanSourceSegment[][] = [[]];
  for (const segment of segments) {
    const parts = segment.text.split('\n');
    parts.forEach((text, index) => {
      if (text) lines[lines.length - 1].push({ ...segment, text });
      if (index < parts.length - 1) lines.push([]);
    });
  }
  const endsWithNewline = segments.at(-1)?.text.endsWith('\n') ?? false;
  if (endsWithNewline && lines.length > 1 && lines.at(-1)?.length === 0) lines.pop();
  return lines;
}
