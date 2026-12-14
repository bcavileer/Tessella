// Shared helpers for the native-core scripts: locate the Lean toolchain, collect
// the generated C for the core, and compile it with leanc.
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

export const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
export const proofs = path.join(root, 'proofs');
export const irDir = path.join(proofs, '.lake', 'build', 'ir');
export const entryModule = 'TessellaNative/Entry';

export function run(command, args, options = {}) {
  return execFileSync(command, args, {
    encoding: 'utf8',
    maxBuffer: 1 << 28,
    ...options,
  });
}

export function leanPrefix() {
  return run('lean', ['--print-prefix'], { cwd: proofs }).trim();
}

export function buildCore() {
  run('lake', ['build', 'TessellaNative', 'bench_native'], { cwd: proofs, stdio: 'pipe' });
}

/**
 * The generated C files of the core: the entry module and every project module
 * it imports (found by following `initialize_tessellaProofs_*` calls). Lean's
 * own `Init` and `Std` modules are not included.
 */
export function coreModules() {
  const seen = new Set();
  const queue = [entryModule];
  while (queue.length > 0) {
    const module = queue.pop();
    if (seen.has(module)) continue;
    const file = path.join(irDir, `${module}.c`);
    if (!existsSync(file)) {
      throw new Error(`Missing ${file}; run: cd proofs && lake build TessellaNative`);
    }
    seen.add(module);
    const source = readFileSync(file, 'utf8');
    for (const match of source.matchAll(/initialize_tessellaProofs_(\w+)\(uint8_t builtin\)/g)) {
      const imported = match[1].replaceAll('_', '/');
      if (imported !== module) queue.push(imported);
    }
  }
  return [...seen].sort();
}

export function generatedC() {
  return coreModules().map((module) => path.join(irDir, `${module}.c`));
}

/** Compile C files with leanc into `outDir`; returns the object paths. */
export function compileC(files, outDir, extraArgs = []) {
  mkdirSync(outDir, { recursive: true });
  const leanc = path.join(leanPrefix(), 'bin', 'leanc');
  return files.map((file) => {
    const relative = path.relative(irDir, file);
    const name = relative.startsWith('..')
      ? path.basename(file, '.c')
      : relative.replaceAll(path.sep, '_').replace(/\.c$/, '');
    const object = path.join(outDir, `${name}.o`);
    run(leanc, ['-c', '-O3', '-DNDEBUG', ...extraArgs, file, '-o', object]);
    return object;
  });
}
