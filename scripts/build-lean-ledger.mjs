#!/usr/bin/env node
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, renameSync, rmSync, statSync } from 'node:fs';
import path from 'node:path';
import { artifacts, snapshotInputs, writeStamp } from './artifact-fingerprint.mjs';
import { root } from './native-common.mjs';

const inputs = snapshotInputs('ledger');
const output = path.join(root, artifacts.ledger.outputDir);
mkdirSync(path.dirname(output), { recursive: true });
const staging = mkdtempSync(`${output}.tmp-`);
try {
  const args = ['-d', 'proofs', 'exe', 'emit_headline_theorems', path.join(staging, 'headline-theorems.json')];
  if (process.platform === 'win32') {
    execFileSync('lake', args, { cwd: root, stdio: 'inherit' });
  } else {
    execFileSync('nice', ['-n', '10', 'lake', ...args], { cwd: root, stdio: 'inherit' });
  }
  const outputFile = path.join(staging, 'headline-theorems.json');
  if (!statSync(outputFile, { throwIfNoEntry: false })?.isFile()) {
    throw new Error('Headline theorem emitter did not produce headline-theorems.json.');
  }
  rmSync(output, { recursive: true, force: true });
  renameSync(staging, output);
  writeStamp('ledger', inputs);
  console.log(`fingerprinted ${artifacts.ledger.outputDir}`);
} finally {
  rmSync(staging, { recursive: true, force: true });
}
