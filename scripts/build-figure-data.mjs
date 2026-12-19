#!/usr/bin/env node
// Emits and fingerprints the Lean-generated data tables for authored figures.
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, renameSync, rmSync, statSync } from 'node:fs';
import path from 'node:path';
import {
  artifacts,
  requiredFigureFiles,
  snapshotInputs,
  writeStamp,
} from './artifact-fingerprint.mjs';
import { root } from './native-common.mjs';

const inputs = snapshotInputs('figures');
const output = path.join(root, artifacts.figures.outputDir);
mkdirSync(path.dirname(output), { recursive: true });
const staging = mkdtempSync(`${output}.tmp-`);
try {
  for (const emitter of ['emit_number_line', 'emit_gilbreath']) {
    execFileSync('lake', ['-d', 'proofs', 'exe', emitter, staging], {
      cwd: root,
      stdio: 'inherit',
    });
  }
  const missing = requiredFigureFiles.filter((file) =>
    !statSync(path.join(staging, file), { throwIfNoEntry: false })?.isFile());
  if (missing.length) throw new Error(`Figure-data emitter did not produce: ${missing.join(', ')}`);
  rmSync(output, { recursive: true, force: true });
  renameSync(staging, output);
  writeStamp('figures', inputs);
  console.log(`fingerprinted ${artifacts.figures.outputDir}`);
} finally {
  rmSync(staging, { recursive: true, force: true });
}
