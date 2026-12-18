import assert from 'node:assert/strict';
import test from 'node:test';
import { collectStaticJavaScriptFiles, numberLineFigureBundles } from './check-bundle-budget.mjs';

const figureNames = ['common-step', 'midpoint', 'diagonal-rearrangement', 'near-misses', 'parity'];
const figureSource = (name) =>
  `src/content/number-theory/numbers-on-the-line/instruments/${name}/instrument.tsx`;

function manifest() {
  const entries = {
    'index.html': { imports: ['src/main.ts'] },
    'src/main.ts': {
      file: 'assets/main.js',
      imports: ['shared.ts'],
      dynamicImports: figureNames.map(figureSource),
    },
    'shared.ts': { file: 'assets/shared.js' },
  };
  for (const name of figureNames) {
    entries[figureSource(name)] = {
      src: figureSource(name),
      file: `assets/${name}.js`,
      isDynamicEntry: true,
      imports: ['shared.ts', `${name}-data.ts`],
    };
    entries[`${name}-data.ts`] = { file: `assets/${name}-data.js` };
  }
  return entries;
}

test('follows static manifest imports, not dynamic imports, for initial JavaScript', () => {
  assert.deepEqual(
    [...collectStaticJavaScriptFiles(manifest(), 'index.html')].sort(),
    ['assets/main.js', 'assets/shared.js'],
  );
});

test('checks every figure as a separate lazy entry and excludes initial shared code', () => {
  const built = manifest();
  const bundles = numberLineFigureBundles(built, new Set(['assets/main.js', 'assets/shared.js']));

  assert.deepEqual(bundles.map(({ name }) => name), figureNames);
  for (const { name, files } of bundles) {
    assert.deepEqual(files, [`assets/${name}.js`, `assets/${name}-data.js`]);
  }
});

test('rejects a figure entry that is no longer lazy', () => {
  const built = manifest();
  built[figureSource('midpoint')].isDynamicEntry = false;

  assert.throws(
    () => numberLineFigureBundles(built, new Set()),
    /The midpoint figure is not emitted as a lazy JavaScript entry/,
  );
});

test('rejects two figures merged into one entry chunk', () => {
  const built = manifest();
  built[figureSource('midpoint')].file = built[figureSource('common-step')].file;

  assert.throws(
    () => numberLineFigureBundles(built, new Set()),
    /The common-step and midpoint figures share one lazy entry chunk/,
  );
});

test('rejects missing static manifest dependencies', () => {
  assert.throws(
    () => collectStaticJavaScriptFiles(manifest(), 'missing-entry'),
    /Build manifest references missing entry "missing-entry"/,
  );
});

test('rejects an initial entry with no JavaScript imports', () => {
  assert.throws(
    () => collectStaticJavaScriptFiles({ 'index.html': { imports: [] } }, 'index.html'),
    /Build manifest entry "index.html" resolves to no JavaScript files/,
  );
});
