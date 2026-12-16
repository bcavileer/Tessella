#!/usr/bin/env node
import { spawnSync } from 'node:child_process';
import { access, mkdir, readFile, readdir, unlink, writeFile } from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { snapshotInputs, writeStamp } from './artifact-fingerprint.mjs';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const proofRoot = path.join(root, 'proofs');
const manifestPath = path.join(root, 'app/src/proof/lean-source-modules.json');
const headlineTheoremsPath = path.join(root, 'app/src/proof/lean-headline-theorems.json');

async function walkChapterTsFiles(dir) {
  const entries = await readdir(dir, { withFileTypes: true });
  const files = [];
  for (const entry of entries) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      files.push(...(await walkChapterTsFiles(full)));
    } else if (
      entry.isFile() &&
      entry.name.endsWith('.ts') &&
      !entry.name.endsWith('.test.ts') &&
      path.basename(dir) === 'chapters'
    ) {
      files.push(full);
    }
  }
  return files;
}

async function deriveHeadlineTheorems() {
  const exported = JSON.parse(runLake(['exe', 'emit_headline_theorems'], { captureStdout: true }));
  const theorems = exported.map(({ name, module, assurance }) => ({
    name,
    module,
    path: `${module.replaceAll('.', '/')}.lean`,
    assurance,
  }));
  const serialized = `${JSON.stringify({ schemaVersion: 1, theorems }, null, 2)}\n`;
  const existing = await readFile(headlineTheoremsPath, 'utf8').catch(() => '');
  if (existing !== serialized) await writeFile(headlineTheoremsPath, serialized);
  return theorems;
}

/** Derive source modules from both cited chapter evidence and the independent proof ledger. */
async function deriveSourceManifest() {
  const sources = [
    ...(await walkChapterTsFiles(path.join(root, 'app/src/content'))),
    path.join(root, 'app/src/proof/tiling-proof-tiers.ts'),
  ];
  const headlineTheorems = await deriveHeadlineTheorems();
  const paths = new Set();
  for (const file of sources) {
    const text = await readFile(file, 'utf8');
    for (const match of text.matchAll(/'(Tessella\/[A-Za-z0-9_/]+\.lean)'/g)) {
      paths.add(match[1]);
    }
    for (const match of text.matchAll(/`(Tessella\/Proofs\/Runtime\/Penrose\/\$\{variant\}\.lean)`/g)) {
      for (const variant of ['P2', 'P3']) {
        paths.add(match[1].replace('${variant}', variant));
      }
    }
  }
  for (const theorem of headlineTheorems) paths.add(theorem.path);
  if (paths.size === 0) {
    throw new Error('Could not derive any Lean source modules from chapter citations, proof tiers, or the headline ledger.');
  }
  const modules = [...paths]
    .sort()
    .map((relPath) => ({
      name: relPath.replace(/\.lean$/, '').replaceAll('/', '.'),
      path: relPath,
    }));
  for (const mod of modules) {
    await access(path.join(proofRoot, mod.path));
  }
  const manifest = { schemaVersion: 1, modules };
  const serialized = `${JSON.stringify(manifest, null, 2)}\n`;
  const existing = await readFile(manifestPath, 'utf8').catch(() => '');
  if (existing !== serialized) {
    await writeFile(manifestPath, serialized);
  }
  return manifest;
}

const manifest = await deriveSourceManifest();
const inputs = snapshotInputs('source');

function runLake(args, { captureStdout = false } = {}) {
  const command = process.platform === 'win32' ? 'lake' : 'nice';
  const commandArgs = process.platform === 'win32' ? ['-d', 'proofs', ...args] : ['-n', '10', 'lake', '-d', 'proofs', ...args];
  const result = spawnSync(command, commandArgs, {
    cwd: root,
    stdio: captureStdout ? ['inherit', 'pipe', 'inherit'] : 'inherit',
    encoding: 'utf8',
  });
  if (result.error) throw result.error;
  if (result.status !== 0) throw new Error(`lake ${args.join(' ')} failed with exit code ${result.status}`);
  return result.stdout;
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
