import { readFileSync } from 'node:fs';
import path from 'node:path';
import { describe, expect, it } from 'vitest';
import { book1 } from '../book-1';
import { LEAN_SOURCE_MODULES } from '@/lib/lean-source';

const proofRoot = path.resolve(import.meta.dirname, '../../../../../proofs');
const artifactRoot = path.resolve(import.meta.dirname, '../../../../public/lean-source');
const declarationNamesByPath = new Map<string, string[]>();

const links = book1.parts
  .flatMap((part) => part.chapters)
  .flatMap((chapter) =>
    (chapter.proofBoundary?.leanLinks ?? [])
      .filter((link) => link.theorem)
      .map((link) => [chapter.id, link.path, link.theorem!] as const),
  );

function isRecord(value: unknown): value is Record<string, unknown> {
  return value !== null && typeof value === 'object' && !Array.isArray(value);
}

function publishedDeclarationNames(file: string): string[] {
  const cached = declarationNamesByPath.get(file);
  if (cached) return cached;

  const module = LEAN_SOURCE_MODULES.find((entry) => entry.path === file);
  if (!module) throw new Error(`Lean source module is not published: ${file}`);
  const value: unknown = JSON.parse(
    readFileSync(path.join(artifactRoot, `${module.name}.json`), 'utf8'),
  );
  if (!isRecord(value) || value.module !== module.name || value.path !== file ||
    !Array.isArray(value.declarations)) {
    throw new Error(`Invalid generated Lean source metadata for ${file}`);
  }
  const names = value.declarations.map((declaration) => {
    if (!isRecord(declaration) || typeof declaration.name !== 'string') {
      throw new Error(`Invalid generated declaration metadata for ${file}`);
    }
    return declaration.name;
  });
  declarationNamesByPath.set(file, names);
  return names;
}

describe('Book 1 Lean links', () => {
  it.each(links)('%s cites %s › %s, which resolves uniquely in the published source', (_id, file, theorem) => {
    expect(LEAN_SOURCE_MODULES.filter((module) => module.path === file)).toHaveLength(1);
    const source = readFileSync(path.join(proofRoot, file), 'utf8');
    const escaped = theorem.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
    const declaration = new RegExp(
      `^(?:@\\[[^\\]]*\\]\\s*)?(?:(?:private|protected|noncomputable)\\s+)*(?:theorem|lemma|def|abbrev|instance)\\s+${escaped}(?=[\\s:({\\[])`,
      'gm',
    );
    expect([...source.matchAll(declaration)]).toHaveLength(1);
    expect(publishedDeclarationNames(file).filter((name) =>
      name === theorem || name.endsWith(`.${theorem}`),
    )).toHaveLength(1);
  });
});
