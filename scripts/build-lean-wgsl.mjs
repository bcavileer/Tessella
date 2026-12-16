#!/usr/bin/env node
// Emits the Lean-generated WGSL and metadata into generated/lean-wgsl and fingerprints them.
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, renameSync, rmSync, statSync } from 'node:fs';
import path from 'node:path';
import { artifacts, requiredWgslFiles, snapshotInputs, writeStamp } from './artifact-fingerprint.mjs';
import { root } from './native-common.mjs';

const inputs = snapshotInputs('wgsl');
const output = path.join(root, artifacts.wgsl.outputDir);
mkdirSync(path.dirname(output), { recursive: true });
const staging = mkdtempSync(`${output}.tmp-`);
try {
  execFileSync('lake', ['-d', 'proofs', 'exe', 'emit_periodic_wgsl', path.join(staging, 'hexagonal.wgsl')], {
    cwd: root,
    stdio: 'inherit',
  });
  const missing = requiredWgslFiles.filter((file) =>
    !statSync(path.join(staging, file), { throwIfNoEntry: false })?.isFile());
  if (missing.length) throw new Error(`WGSL emitter did not produce: ${missing.join(', ')}`);
  rmSync(output, { recursive: true, force: true });
  renameSync(staging, output);
  writeStamp('wgsl', inputs);
  console.log(`fingerprinted ${artifacts.wgsl.outputDir}`);
} finally {
  rmSync(staging, { recursive: true, force: true });
}
