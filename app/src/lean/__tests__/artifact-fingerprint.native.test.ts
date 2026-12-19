import { copyFileSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { afterEach, expect, it } from 'vitest';

type Fingerprint = typeof import('../../../../scripts/artifact-fingerprint.mjs');

const roots: string[] = [];
afterEach(() => {
  for (const root of roots.splice(0)) rmSync(root, { recursive: true, force: true });
});

// The module resolves its repository root from its own location, so a copy in a
// scratch tree fingerprints that tree.
async function scratchRepository() {
  const root = mkdtempSync(path.join(os.tmpdir(), 'tessella-fingerprint-'));
  roots.push(root);
  const write = (file: string, text: string) => {
    mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
    writeFileSync(path.join(root, file), text);
  };
  for (const file of [
    'proofs/Tessella/Exact/Core.lean', 'proofs/Tessella/Native/Entry.lean',
    'proofs/Tools/EmitWgsl.lean', 'proofs/lean-toolchain', 'proofs/lakefile.toml',
    'proofs/lake-manifest.json', 'proofs/Tessella/Proofs/Ledger.lean',
    'proofs/Tools/EmitHeadlineTheorems.lean', 'scripts/build-lean-ledger.mjs',
  ]) write(file, `-- ${file}\n`);
  write('generated/lean-wgsl/hexagonal.wgsl', 'shader');
  write('generated/lean-wgsl/hexagonal.json', '{}');
  write('scripts/build-lean-wgsl.mjs', '');
  const module = path.join(root, 'scripts', 'artifact-fingerprint.mjs');
  copyFileSync(path.resolve('scripts/lean-source-manifest.mjs'), path.join(root, 'scripts', 'lean-source-manifest.mjs'));
  copyFileSync(path.resolve('scripts/artifact-fingerprint.mjs'), module);
  const fingerprint = await import(pathToFileURL(module).href) as Fingerprint;
  return { fingerprint, write };
}

it('reports missing, stale and modified WGSL artifacts', async () => {
  const { fingerprint, write } = await scratchRepository();
  expect(fingerprint.checkStamp('wgsl')).toMatch(/no fingerprint .*npm run build:wgsl/);
  fingerprint.writeStamp('wgsl');
  expect(fingerprint.checkStamp('wgsl')).toBeNull();

  write('proofs/Tessella/Exact/Core.lean', '-- edited exact\n');
  expect(fingerprint.checkStamp('wgsl')).toMatch(/stale; inputs changed .*proofs\/Tessella\/Exact\/Core\.lean/);
  fingerprint.writeStamp('wgsl');
  write('proofs/Tools/EmitWgsl.lean', '-- updated emitter\n');
  expect(fingerprint.checkStamp('wgsl')).toMatch(/proofs\/Tools\/EmitWgsl\.lean/);
  fingerprint.writeStamp('wgsl');

  write('generated/lean-wgsl/hexagonal.wgsl', 'hand-edited shader');
  expect(fingerprint.checkStamp('wgsl')).toMatch(/differ from the build .*hexagonal\.wgsl/);
});

it('reports missing, stale and modified figure-data artifacts', async () => {
  const { fingerprint, write } = await scratchRepository();
  write('proofs/Tessella/Exact/NumberLine.lean', '-- exact figure data\n');
  write('proofs/Tools/EmitNumberLine.lean', '-- emitter\n');
  write('proofs/Tessella/Exact/Gilbreath.lean', '-- exact figure data\n');
  write('proofs/Tools/EmitGilbreath.lean', '-- emitter\n');
  write('scripts/build-figure-data.mjs', '// builder\n');
  for (const file of fingerprint.requiredFigureFiles) {
    write(`generated/figure-data/${file}`, '[]\n');
  }

  expect(fingerprint.checkStamp('figures')).toMatch(/no fingerprint .*npm run build:figures/);
  fingerprint.writeStamp('figures');
  expect(fingerprint.checkStamp('figures')).toBeNull();

  write('proofs/Tessella/Exact/NumberLine.lean', '-- changed exact data\n');
  expect(fingerprint.checkStamp('figures')).toMatch(/stale; inputs changed .*NumberLine\.lean/);
  fingerprint.writeStamp('figures');
  write('generated/figure-data/common-step.json', '[{"edited":true}]\n');
  expect(fingerprint.checkStamp('figures')).toMatch(/differ from the build .*common-step\.json/);
});

it('reports missing, stale and modified headline-ledger artifacts', async () => {
  const { fingerprint, write } = await scratchRepository();
  write('proofs/Tessella/Proofs/Ledger.lean', '-- typed ledger\n');
  write('proofs/Tools/EmitHeadlineTheorems.lean', '-- emitter\n');
  write('scripts/build-lean-ledger.mjs', '// builder\n');
  write('generated/lean-ledger/headline-theorems.json', '{"schemaVersion":1,"theorems":[{}]}');

  expect(fingerprint.checkStamp('ledger')).toMatch(/no fingerprint .*npm run build:ledger/);
  fingerprint.writeStamp('ledger');
  expect(fingerprint.checkStamp('ledger')).toBeNull();

  write('proofs/Tessella/Proofs/Ledger.lean', '-- updated ledger\n');
  expect(fingerprint.checkStamp('ledger')).toMatch(/stale; inputs changed .*Ledger\.lean/);
  fingerprint.writeStamp('ledger');

  write('generated/lean-ledger/headline-theorems.json', '{"schemaVersion":1,"theorems":[]}');
  expect(fingerprint.checkStamp('ledger')).toMatch(/differ from the build .*headline-theorems\.json/);
});

it('ensures the headline ledger before checking published source', async () => {
  const { fingerprint } = await scratchRepository();
  expect(fingerprint.withArtifactDependencies(['source'])).toEqual(['ledger', 'source']);
  expect(fingerprint.checkStamp('source')).toContain('Run npm run build:ledger.');
});

it('reports missing, stale and modified Lean source artifacts', async () => {
  const { fingerprint, write } = await scratchRepository();
  write('generated/lean-ledger/headline-theorems.json', JSON.stringify({
    schemaVersion: 1,
    theorems: [{ name: 'sample', module: 'Tessella.Proofs.Theorem', assurance: 'exactModel' }],
  }));
  fingerprint.writeStamp('ledger');
  write('app/src/proof/tiling-proof-tiers.ts', "const tier = 'Tessella/Proofs/Tier.lean';\n");
  write('app/src/content/geometry/periodic/chapters/sample.ts', "const citation = 'Tessella/Proofs/Theorem.lean';\n");
  write('app/src/content/geometry/periodic/book.ts', '// book metadata\n');
  write('proofs/Tessella/Proofs/Theorem.lean', 'import Tessella.Exact.NumberLine\n-- theorem uses midpoint\n');
  write('proofs/Tessella/Exact/NumberLine.lean', '/-- The midpoint of two numbers. -/\ndef midpoint := 0\n');
  write('proofs/Tessella/Proofs/New.lean', '-- not yet cited\n');
  write('proofs/Tessella/Proofs/Tier.lean', '-- proof tier\n');
  write('proofs/Tools/ExportSource.lean', '-- exporter\n');
  write('scripts/build-lean-source.mjs', '// generator\n');
  write('app/public/lean-source/Tessella.Proofs.Theorem.json', '{}');

  expect(fingerprint.checkStamp('source')).toMatch(/no fingerprint .*npm run build:lean-source/);
  fingerprint.writeStamp('source');
  expect(fingerprint.checkStamp('source')).toBeNull();

  write('proofs/Tessella/Proofs/Theorem.lean', 'import Tessella.Exact.NumberLine\n-- edited theorem\n');
  expect(fingerprint.checkStamp('source')).toMatch(/stale; inputs changed .*Tessella\/Proofs\/Theorem\.lean/);
  fingerprint.writeStamp('source');

  write('app/src/content/geometry/periodic/chapters/sample.ts', "const citation = 'Tessella/Proofs/Theorem.lean'; // prose edit\n");
  expect(fingerprint.checkStamp('source')).toBeNull();

  write('proofs/Tessella/Exact/NumberLine.lean', '/-- The point halfway between two numbers. -/\ndef midpoint := 0\n');
  expect(fingerprint.checkStamp('source')).toMatch(/stale; inputs changed .*Tessella\/Exact\/NumberLine\.lean/);
  fingerprint.writeStamp('source');
  write('app/src/content/geometry/periodic/book.ts', '// unrelated book edit\n');
  expect(fingerprint.checkStamp('source')).toBeNull();

  write('app/src/content/geometry/periodic/chapters/sample.ts', "const citation = 'Tessella/Proofs/New.lean';\n");
  expect(fingerprint.checkStamp('source')).toMatch(/stale; inputs changed .*published Lean module list/);
  fingerprint.writeStamp('source');

  write('app/src/proof/tiling-proof-tiers.ts', "const tier = 'Tessella/Proofs/Tier.lean'; // summary edit\n");
  expect(fingerprint.checkStamp('source')).toBeNull();

  write('app/public/lean-source/Tessella.Proofs.Theorem.json', '{"edited":true}');
  expect(fingerprint.checkStamp('source')).toMatch(/differ from the build .*Tessella\.Proofs\.Theorem\.json/);
});

it.each(['{"kind":', 'null', '{"kind":"wgsl","inputs":[],"outputs":{}}'])(
  'reports a malformed fingerprint rather than throwing (%s)', async (stamp) => {
    const { fingerprint, write } = await scratchRepository();
    write('generated/lean-wgsl/lean-wgsl.fingerprint', stamp);
    expect(fingerprint.checkStamp('wgsl')).toMatch(/fingerprint is .*malformed .*npm run build:wgsl/);
  },
);

it('invalidates Wasm for a Binaryen upgrade but not unrelated inputs', async () => {
  const { fingerprint, write } = await scratchRepository();
  const lock = (version: string, unrelated: string) => JSON.stringify({
    packages: { 'node_modules/binaryen': { version, integrity: 'checksum' }, unrelated },
  });
  write('package-lock.json', lock('132.0.0', 'old'));
  write('generated/lean-native/tessella-core.wasm', 'core');
  write('native/bridge.c', 'bridge');
  write('native/shims.cpp', 'shims');
  write('scripts/build-lean-wasm.mjs', '');
  write('scripts/native-common.mjs', '');
  fingerprint.writeStamp('wasm');
  fingerprint.writeStamp('wgsl');
  write('native/smoke.c', 'not linked into the Wasm core');
  write('proofs/Tessella/Proofs/Theorem.lean', '-- proofs only');
  write('proofs/Tessella/Exact/notes.md', 'not Lean');
  write('package-lock.json', lock('132.0.0', 'new'));
  expect(fingerprint.checkStamp('wasm')).toBeNull();
  expect(fingerprint.checkStamp('wgsl')).toBeNull();
  write('package-lock.json', lock('133.0.0', 'new'));
  expect(fingerprint.checkStamp('wasm')).toMatch(/package-lock\.json \(node_modules\/binaryen\)/);
  expect(fingerprint.checkStamp('wgsl')).toBeNull();
  write('package-lock.json', lock('132.0.0', 'new'));
  write('native/bridge.c', 'changed bridge');
  expect(fingerprint.checkStamp('wasm')).toMatch(/native\/bridge\.c/);
  expect(fingerprint.checkStamp('wgsl')).toBeNull();
});
