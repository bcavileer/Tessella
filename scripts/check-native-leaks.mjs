#!/usr/bin/env node
// Looks for memory leaks in the native core under the WebAssembly runtime
// configuration, using Valgrind. The build is 32-bit (-m32) because WebAssembly is
// 32-bit: Lean's small natural numbers stop at 2^31 there, and generated code that
// is correct for 64-bit pointers can leak (Lean 4.36's Float.ofNat did).
//
// Each generator runs 1 and then 20 times; retained heap must not grow. Needs
// valgrind, a 32-bit gcc toolchain (gcc-multilib, g++-multilib) and libc6-dbg:i386.
//
//   node scripts/check-native-leaks.mjs
import { existsSync } from 'node:fs';
import path from 'node:path';
import { root, run } from './native-common.mjs';

const profile = path.join(root, '.cache', 'native', 'profile32');
console.log('building the 32-bit runtime configuration (first run compiles ~830 files)');
run('node', [path.join(root, 'scripts', 'build-lean-wasm.mjs'), '--native', '--m32'], { stdio: 'inherit' });

const objects = run('sh', ['-c',
  `ls ${path.join(root, '.cache/native/obj-native32')}/*/*.o | grep -v smoke_main`]).trim().split('\n');
const driver = path.join(profile, 'leak-driver');
const flags = ['-m32', '-msse2', '-mfpmath=sse'];
run('cc', [...flags, '-c', '-g', '-O1', path.join(root, 'native', 'leak-driver.c'), '-o', `${driver}.o`]);
run('c++', [...flags, '-o', driver, '-Wl,--gc-sections', ...objects, `${driver}.o`, '-lm']);
if (!existsSync(driver)) throw new Error('driver was not built');

function inUse(generator, count) {
  // valgrind reports on stderr, which execFileSync only returns on failure.
  const result = run('sh', ['-c', `valgrind --tool=memcheck '${driver}' ${generator} ${count} 2>&1`]);
  const match = /in use at exit: ([\d,]+) bytes in ([\d,]+) blocks/.exec(result);
  if (!match) throw new Error(`no valgrind summary for ${generator} x${count}:\n${result}`);
  return Number(match[1].replaceAll(',', ''));
}

// Anything above this per extra call is a leak; one-off runtime constants are not.
const ALLOWED_GROWTH_PER_CALL = 64;
let failed = false;
for (const generator of ['rhombi', 'p2']) {
  const once = inUse(generator, 1);
  const many = inUse(generator, 20);
  const perCall = (many - once) / 19;
  const ok = perCall <= ALLOWED_GROWTH_PER_CALL;
  failed ||= !ok;
  console.log(`${ok ? 'ok  ' : 'FAIL'} ${generator}: retained ${once} B after 1 call, ${many} B after 20 ` +
    `(${perCall.toFixed(0)} B per extra call)`);
}
if (failed) process.exitCode = 1;
