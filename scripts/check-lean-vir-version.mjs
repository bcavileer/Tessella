#!/usr/bin/env node
import { readFile } from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const toolchain = (await readFile(path.join(root, 'proofs', 'lean-toolchain'), 'utf8')).trim();
const wasmToolchain =
  (await readFile(path.join(root, 'proofs-wasm', 'lean-toolchain'), 'utf8')).trim();
const lakefile = await readFile(path.join(root, 'proofs-wasm', 'lakefile.lean'), 'utf8');
const wasmManifest = JSON.parse(
  await readFile(path.join(root, 'proofs-wasm', 'lake-manifest.json'), 'utf8'),
);
const virManifest = wasmManifest.packages.find((item) => item.name === 'lean_vir');
const expectedVersion = toolchain.match(/lean4:v(.+)$/)?.[1];
const virVersion = lakefile.match(/github\.com\/leanprover\/lean-vir"\s+@\s+"v([^"]+)"/)?.[1];

if (!expectedVersion || !virVersion || expectedVersion !== virVersion) {
  throw new Error(
    `lean_vir v${virVersion ?? '?'} must match the Lean toolchain v${expectedVersion ?? '?'} .`,
  );
}
if (wasmToolchain !== toolchain) {
  throw new Error(
    `proofs-wasm toolchain ${wasmToolchain} must match proofs toolchain ${toolchain}.`,
  );
}
if (virManifest?.inputRev !== `v${expectedVersion}`) {
  throw new Error(
    `proofs-wasm lake-manifest inputRev must be v${expectedVersion} for lean_vir.`,
  );
}
if (/lean_vir|Vir\./.test(await readFile(path.join(root, 'proofs', 'lakefile.lean'), 'utf8'))) {
  throw new Error('The proof package must not require or reference lean_vir.');
}
const proofManifest = JSON.parse(
  await readFile(path.join(root, 'proofs', 'lake-manifest.json'), 'utf8'),
);
if (proofManifest.packages.some((item) => item.name === 'lean_vir')) {
  throw new Error('The proof manifest must not contain lean_vir.');
}

console.log(`Lean ${expectedVersion} and lean_vir v${virVersion} match.`);
