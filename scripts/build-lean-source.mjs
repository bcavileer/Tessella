#!/usr/bin/env node
import { spawnSync } from 'node:child_process';
import { mkdir, readdir, unlink } from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { snapshotInputs, writeStamp } from './artifact-fingerprint.mjs';
import { deriveLeanSourceManifest } from './lean-source-manifest.mjs';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const proofRoot = path.join(root, 'proofs');
const { moduleManifest: manifest } = deriveLeanSourceManifest(root);
const inputs = snapshotInputs('source');

function runLake(args) {
  const command = process.platform === 'win32' ? 'lake' : 'nice';
  const commandArgs = process.platform === 'win32' ? ['-d', 'proofs', ...args] : ['-n', '10', 'lake', '-d', 'proofs', ...args];
  const result = spawnSync(command, commandArgs, {
    cwd: root,
    stdio: 'inherit',
  });
  if (result.error) throw result.error;
  if (result.status !== 0) throw new Error(`lake ${args.join(' ')} failed with exit code ${result.status}`);
}

const targets = manifest.modules.map(({ name }) => `+${name}:highlighted`);
runLake(['build', ...targets]);

const outputDir = path.join(root, 'app/public/lean-source');
await mkdir(outputDir, { recursive: true });
const oldOutputs = await readdir(outputDir, { withFileTypes: true });
await Promise.all(oldOutputs
  .filter((entry) => entry.isFile() && entry.name.endsWith('.json'))
  .map((entry) => unlink(path.join(outputDir, entry.name))));

const exportArgs = ['exe', 'tessella_source_export', outputDir];
for (const module of manifest.modules) {
  const highlightedPath = path.join(proofRoot, '.lake/build/highlighted', `${module.name.replaceAll('.', '/')}.json`);
  exportArgs.push(
    module.name,
    module.path,
    path.join(proofRoot, module.path),
    highlightedPath,
  );
}
runLake(exportArgs);
writeStamp('source', inputs);

console.log(`Generated SubVerso source data for ${manifest.modules.length} Lean modules.`);
