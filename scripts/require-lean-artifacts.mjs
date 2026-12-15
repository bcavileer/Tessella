#!/usr/bin/env node
// Fails when a Lean-generated artifact is missing or older than its sources.
//
//   node scripts/require-lean-artifacts.mjs [--warn] [wasm] [wgsl] [source]
//
// With no kinds, checks all three. `--warn` reports problems without failing (used by dev).
import { artifacts, checkStamp } from './artifact-fingerprint.mjs';

const args = process.argv.slice(2);
const warn = args.includes('--warn');
const kinds = args.filter((arg) => arg !== '--warn');
const problems = (kinds.length > 0 ? kinds : Object.keys(artifacts))
  .map((kind) => checkStamp(kind))
  .filter((problem) => problem !== null);
for (const problem of problems) console.error(`${warn ? 'warning' : 'error'}: ${problem}`);
if (problems.length > 0 && !warn) process.exit(1);
