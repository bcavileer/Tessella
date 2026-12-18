import { existsSync, readdirSync, readFileSync, statSync } from 'node:fs';
import path from 'node:path';
import { describe, expect, it } from 'vitest';
import { SERIES } from '../catalog/lookup';

const root = path.resolve(import.meta.dirname, '../../..');
const src = path.join(root, 'app/src');

const TOP_LEVEL = [
  'catalog', 'content', 'gpu', 'instrument-kit', 'lean', 'proof',
  'reader', 'site', 'test', 'tilings', 'ui', 'workbench',
];

// Folder -> folders it may import. Everything not listed here is forbidden.
const MAY_IMPORT: Record<string, readonly string[]> = {
  gpu: [],
  lean: [],
  ui: [],
  'tilings/generate': ['lean'],
  'tilings/scene': ['tilings/generate', 'lean'],
  'tilings/draw': ['tilings/generate', 'tilings/scene', 'gpu', 'lean'],
  'tilings/viewer': ['tilings/generate', 'tilings/scene', 'tilings/draw', 'ui', 'lean'],
  'instrument-kit': ['ui'],
  content: ['tilings/generate', 'tilings/scene', 'instrument-kit', 'ui', 'lean', 'gpu'],
  catalog: ['content', 'tilings/generate', 'tilings/scene'],
  site: ['catalog', 'tilings', 'ui'],
  proof: ['catalog', 'tilings', 'site', 'ui', 'lean'],
  workbench: ['catalog', 'tilings', 'site', 'ui', 'proof', 'lean', 'gpu'],
  reader: ['catalog', 'content', 'tilings', 'site', 'ui', 'proof', 'instrument-kit'],
};

function walk(dir: string): string[] {
  return readdirSync(dir).flatMap((name) => {
    const full = path.join(dir, name);
    return statSync(full).isDirectory() ? walk(full) : [full];
  });
}

const isTest = (file: string) => /\.test\.tsx?$|[\\/]test[\\/]|__tests__/.test(file);
const sources = walk(src).filter((file) => /\.tsx?$/.test(file) && !isTest(file));

function groupOf(rel: string): string {
  const parts = rel.split('/');
  return parts[0] === 'tilings' ? `tilings/${parts[1]}` : parts[0];
}

function importsOf(file: string): string[] {
  const text = readFileSync(file, 'utf8');
  return [...text.matchAll(/(?:from|import)\s*\(?\s*['"]([^'"]+)['"]/g)].map((match) => match[1]);
}

function staticImportsOf(file: string): string[] {
  const text = readFileSync(file, 'utf8');
  return [...text.matchAll(/\bimport\s+(?!\()\s*(?:[^'"]*?\s+from\s*)?['"]([^'"]+)['"]/g)]
    .map((match) => match[1]);
}

function resolveGroup(file: string, specifier: string): string | undefined {
  const target = specifier.startsWith('@/')
    ? specifier.slice(2)
    : specifier.startsWith('.')
      ? path.relative(src, path.resolve(path.dirname(file), specifier)).split(path.sep).join('/')
      : undefined;
  return target === undefined || target.startsWith('..') ? undefined : groupOf(target);
}

describe('source layout', () => {
  it('keeps the number-line book and instrument independent of tiling and GPU code', () => {
    const numberTheory = path.join(src, 'content/number-theory');
    expect(existsSync(numberTheory)).toBe(true);
    const files = [
      ...walk(numberTheory).filter((file) => /\.tsx?$/.test(file) && !isTest(file)),
      path.join(src, 'instrument-kit/number-line-stage.tsx'),
      path.join(src, 'instrument-kit/number-line-model.ts'),
    ];
    const violations = files.flatMap((file) => staticImportsOf(file)
      .filter((specifier) => /(?:^|\/)(?:tilings|gpu)(?:\/|$)|webgpu|webgl/i.test(specifier))
      .map((specifier) => `${path.relative(src, file)} -> ${specifier}`));
    expect(violations).toEqual([]);
  });

  it('keeps catalog Series keys aligned with the active content folders', () => {
    const folders = readdirSync(path.join(src, 'content'), { withFileTypes: true })
      .filter((entry) => entry.isDirectory() && entry.name !== '__tests__')
      .map((entry) => entry.name)
      .sort();
    expect(Object.keys(SERIES).sort()).toEqual(folders);
  });

  it('has only the documented top-level folders', () => {
    const entries = readdirSync(src).filter((name) => statSync(path.join(src, name)).isDirectory());
    expect(entries.sort()).toEqual([...TOP_LEVEL].sort());
  });

  it('lets each folder import only the folders it is allowed to', () => {
    const violations: string[] = [];
    for (const file of sources) {
      const rel = path.relative(src, file).split(path.sep).join('/');
      const own = groupOf(rel);
      const allowed = MAY_IMPORT[own];
      if (!allowed) continue;
      for (const specifier of staticImportsOf(file)) {
        const target = resolveGroup(file, specifier);
        if (!target || target === own) continue;
        const ok = allowed.some((entry) => target === entry || target.startsWith(`${entry}/`));
        if (!ok) violations.push(`${rel} -> ${specifier}`);
      }
    }
    expect(violations).toEqual([]);
  });

  it('keeps React out of the engine and Lean bridge', () => {
    const offenders = sources
      .filter((file) => /^(lean|gpu|tilings\/(generate|scene))\//.test(path.relative(src, file).split(path.sep).join('/')))
      .filter((file) => importsOf(file).some((specifier) => specifier === 'react' || specifier.startsWith('react/')));
    expect(offenders).toEqual([]);
  });

  it('keeps workbench and proof-ledger code behind route-level dynamic imports', () => {
    const app = readFileSync(path.join(src, 'App.tsx'), 'utf8');
    expect(app).toContain('lazy(() => import("@/proof/proof-browser-page"))');
    expect(app).toContain('lazy(() => import("@/proof/lean-source-page"))');
    expect(staticImportsOf(path.join(src, 'App.tsx')).some((specifier) =>
      specifier.startsWith('@/reader/book-page') || specifier.startsWith('@/reader/part-page'))).toBe(false);

    const instrumentPage = readFileSync(path.join(src, 'reader/instrument-page.tsx'), 'utf8');
    expect(instrumentPage).toContain("lazy(() => import('@/workbench/workbench-page'))");
    expect(instrumentPage).toContain("lazy(() => import('@/content/geometry/e8/explorer/page'))");

    const readerFiles = walk(path.join(src, 'reader')).filter((file) => /\.tsx?$/.test(file) && !isTest(file));
    const eagerWorkbenchImports = readerFiles.flatMap((file) => staticImportsOf(file)
      .filter((specifier) => specifier.startsWith('@/workbench/'))
      .map((specifier) => `${path.relative(src, file)} -> ${specifier}`));
    expect(eagerWorkbenchImports).toEqual([]);

    const figure = path.join(src, 'reader/chapter-figure.tsx');
    expect(staticImportsOf(figure).some((specifier) => specifier.startsWith('@/workbench/'))).toBe(false);
    const chapterPage = readFileSync(path.join(src, 'reader/chapter-page.tsx'), 'utf8');
    expect(chapterPage).toContain("import('./chapter-figure')");
    const moveChapter = path.join(src, 'content/geometry/periodic/chapters/moves-that-change-nothing.ts');
    expect(staticImportsOf(moveChapter).some((specifier) => specifier.includes('square-grid-symmetry/instrument'))).toBe(false);
    expect(importsOf(moveChapter).some((specifier) => specifier.includes('square-grid-symmetry/instrument'))).toBe(true);
    const numberLineChapters = walk(path.join(src, 'content/number-theory/numbers-on-the-line/chapters'))
      .filter((file) => file.endsWith('.ts'));
    expect(numberLineChapters).toHaveLength(5);
    for (const chapter of numberLineChapters) {
      const name = path.relative(src, chapter);
      expect(staticImportsOf(chapter).filter((specifier) => specifier.includes('/instruments/')), name).toEqual([]);
      expect(importsOf(chapter).some((specifier) => /\/instruments\/[^/]+\/instrument$/.test(specifier)), name).toBe(true);
    }
    const oldLedgerJsonImports = sources.filter((file) =>
      staticImportsOf(file).some((specifier) =>
        specifier.includes('lean-headline-theorems.json') || specifier.includes('lean-source-modules.json')));
    expect(oldLedgerJsonImports).toEqual([]);
    expect(staticImportsOf(path.join(src, 'proof/proof-ledger.ts'))).toContain('virtual:tessella-proof-data');
    expect(staticImportsOf(path.join(src, 'proof/lean-source.ts'))).toContain('virtual:tessella-proof-data');
  });

  it('limits the worker and scripts to the engine core', () => {
    const allowed = /^@\/(lean|tilings\/(generate|scene)|tilings\/draw\/svg)(\/|$)/;
    const files = [...walk(path.join(root, 'worker')), ...walk(path.join(root, 'scripts'))]
      .filter((file) => /\.(ts|mjs)$/.test(file));
    const offenders = files.flatMap((file) => importsOf(file)
      .filter((specifier) => specifier.startsWith('@/') && !allowed.test(specifier))
      .map((specifier) => `${path.relative(root, file)} -> ${specifier}`));
    expect(offenders).toEqual([]);
  });

  it('only names app source paths that exist', () => {
    const files = [...walk(path.join(root, 'e2e')), ...walk(path.join(root, 'scripts'))]
      .filter((file) => /\.(ts|mjs)$/.test(file));
    const missing = files.flatMap((file) => [...readFileSync(file, 'utf8').matchAll(/['"`]\/src\/([\w./-]+)['"`]/g)]
      .map((match) => match[1])
      .filter((rel) => !['', '.ts', '.tsx'].some((ext) => existsSync(path.join(src, rel + ext))))
      .map((rel) => `${path.relative(root, file)} -> /src/${rel}`));
    expect(missing).toEqual([]);
  });
});
