#!/usr/bin/env node
// Bundles scripts/bench-generators.ts with esbuild (so the app's `@/` alias and
// extensionless imports resolve) and runs it under Node.
import { build } from 'esbuild';
import { mkdtemp, rm } from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const dir = await mkdtemp(path.join(os.tmpdir(), 'tessella-bench-'));
const outfile = path.join(dir, 'bench-generators.mjs');
try {
  await build({
    entryPoints: [path.join(root, 'scripts', 'bench-generators.ts')],
    bundle: true,
    platform: 'node',
    format: 'esm',
    outfile,
    alias: { '@': path.join(root, 'client', 'src') },
    logLevel: 'error',
  });
  process.env.TESSELLA_ROOT = root;
  await import(pathToFileURL(outfile).href);
} finally {
  await rm(dir, { recursive: true, force: true });
}
