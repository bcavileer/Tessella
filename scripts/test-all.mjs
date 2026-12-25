#!/usr/bin/env node
import { spawnSync } from 'node:child_process';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.dirname(path.dirname(fileURLToPath(import.meta.url)));
const npmCli = process.env.npm_execpath;
if (!npmCli) throw new Error('Run this verifier through `npm run test:all`.');

const npmRun = (name, args = [], env = process.env) => ({
  label: `npm run ${name}${args.length ? ` ${args.join(' ')}` : ''}`,
  command: process.execPath,
  args: [npmCli, 'run', name, ...args],
  cwd: root,
  env,
});

const checks = [
  npmRun('check'),
  npmRun('test:bundle-budget'),
  npmRun('test:reference-repos'),
  {
    label: 'lake -d proofs build',
    command: 'lake',
    args: ['-d', 'proofs', 'build'],
    cwd: root,
    env: process.env,
  },
  {
    label: 'Lean headline axiom & Float-boundary checks',
    command: 'lake',
    args: ['-d', 'proofs', 'exe', 'check_headline_axioms'],
    cwd: root,
    env: process.env,
  },
  {
    label: 'Lean test suite',
    command: 'lake',
    args: ['-d', 'proofs', 'test'],
    cwd: root,
    env: process.env,
  },
  npmRun('build:ledger'),
  npmRun('build:lean-source'),
  npmRun('build:figures'),
  npmRun('build:wgsl'),
  npmRun('build:wasm'),
  npmRun('native:audit'),
  npmRun('native:smoke'),
  npmRun('test', ['--', '--bail=1'], {
    ...process.env,
    TESSELLA_REQUIRE_NATIVE: '1',
  }),
  npmRun('test:e2e'),
  npmRun('test:e2e:runtime'),
  npmRun('test:e2e:gpu'),
  npmRun('test:pwa'),
  npmRun('test:worker'),
  npmRun('build'),
];

for (const check of checks) {
  console.log(`\n=== ${check.label} ===`);
  const result = spawnSync(check.command, check.args, {
    cwd: check.cwd,
    env: check.env,
    stdio: 'inherit',
  });
  if (result.error) {
    console.error(`Unable to start ${check.label}: ${result.error.message}`);
    process.exitCode = 1;
    break;
  }
  if (result.status !== 0) {
    const outcome = result.status === null ? `signal ${result.signal}` : `exit code ${result.status}`;
    console.error(`${check.label} failed (${outcome}); remaining checks were not run.`);
    process.exitCode = result.status ?? 1;
    break;
  }
}
