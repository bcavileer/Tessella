#!/usr/bin/env node
// Looks for memory leaks in the native core under the WebAssembly runtime
// configuration, using Valgrind. The build is 32-bit (-m32) because WebAssembly is
// 32-bit: Lean's small natural numbers stop at 2^31 there, and generated code that
// is correct for 64-bit pointers can leak (Lean 4.36's Float.ofNat did).
//
// Each generator runs 1 and then 5 times; retained heap must not grow per call.
// Deep precision paths are covered by the Wasm memory-flatness tests. Needs
// valgrind, a 32-bit gcc toolchain (gcc-multilib, g++-multilib) and libc6-dbg:i386;
// `bash .devcontainer/setup-profiling.sh` installs them.
//
//   node scripts/check-native-leaks.mjs
import { spawn } from 'node:child_process';
import { existsSync, mkdtempSync, rmSync } from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { root, run } from './native-common.mjs';

/** Fails early, with the fix, when the tools this check needs are not installed. */
function requireTools() {
  const problems = [];
  try {
    run('valgrind', ['--version']);
  } catch {
    problems.push('valgrind is not installed');
  }
  const dir = mkdtempSync(path.join(os.tmpdir(), 'tessella-leak-tools-'));
  try {
    const probe = path.join(dir, 'probe');
    run('sh', ['-c', `printf 'int main(void){return 0;}' | cc -m32 -x c - -o '${probe}'`]);
    run('sh', ['-c', `valgrind -q '${probe}'`]);
  } catch {
    problems.push(
      'cannot build and run a 32-bit program under valgrind (needs gcc-multilib and libc6-dbg:i386)',
    );
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
  if (problems.length > 0) {
    console.error(`Cannot run the leak check:\n  - ${problems.join('\n  - ')}`);
    console.error('Install the tools with: bash .devcontainer/setup-profiling.sh');
    process.exit(1);
  }
}
requireTools();

const profile = path.join(root, '.cache', 'native', 'profile32');
console.log('building the 32-bit runtime configuration (first run compiles ~830 files)');
run('node', [path.join(root, 'scripts', 'build-lean-wasm.mjs'), '--native', '--m32', '--jobs', '1'], { stdio: 'inherit' });

const objects = run('sh', ['-c',
  `ls ${path.join(root, '.cache/native/obj-native32')}/*/*.o | grep -v smoke_main`]).trim().split('\n');
const driver = path.join(profile, 'leak-driver');
const flags = ['-m32', '-msse2', '-mfpmath=sse'];
run('cc', [...flags, '-c', '-g', '-O1', path.join(root, 'native', 'leak-driver.c'), '-o', `${driver}.o`]);
run('c++', [...flags, '-o', driver, '-Wl,--gc-sections', ...objects, `${driver}.o`, '-lm']);
if (!existsSync(driver)) throw new Error('driver was not built');

async function inUse(generator, count) {
  console.log(`  ${generator}: starting ${count}-call run`);
  const started = Date.now();
  const child = spawn('valgrind', ['--tool=memcheck', '--error-exitcode=1', driver, generator, String(count)], {
    stdio: ['ignore', 'inherit', 'pipe'],
  });
  let result = '';
  child.stderr.setEncoding('utf8');
  child.stderr.on('data', (chunk) => { result += chunk; });
  const heartbeat = setInterval(() => {
    console.log(`  ${generator}: ${count}-call run still active (${Math.floor((Date.now() - started) / 1000)}s)`);
  }, 10_000);
  let exit;
  try {
    exit = await new Promise((resolve, reject) => {
      child.once('error', reject);
      child.once('close', (code, signal) => resolve({ code, signal }));
    });
  } finally {
    clearInterval(heartbeat);
  }
  if (exit.code !== 0) {
    throw new Error(`valgrind failed for ${generator} x${count} (exit ${exit.code}, signal ${exit.signal}):\n${result}`);
  }
  const match = /in use at exit: ([\d,]+) bytes in ([\d,]+) blocks/.exec(result);
  if (!match) throw new Error(`no valgrind summary for ${generator} x${count}:\n${result}`);
  return Number(match[1].replaceAll(',', ''));
}

// Anything above this per extra call is a leak; one-off runtime constants are not.
const ALLOWED_GROWTH_PER_CALL = 64;
const REPEATED_CALLS = 5;
let failed = false;
const generators = ['periodic', 'ammann', 'p1', 'p2', 'p3'];
for (const [index, generator] of generators.entries()) {
  console.log(`[${index + 1}/${generators.length}] checking ${generator}`);
  const once = await inUse(generator, 1);
  const many = await inUse(generator, REPEATED_CALLS);
  const perCall = (many - once) / (REPEATED_CALLS - 1);
  const ok = perCall <= ALLOWED_GROWTH_PER_CALL;
  failed ||= !ok;
  console.log(`${ok ? 'ok  ' : 'FAIL'} ${generator}: retained ${once} B after 1 call, ${many} B after ${REPEATED_CALLS} ` +
    `(${perCall.toFixed(0)} B per extra call)`);
}
if (failed) process.exitCode = 1;
