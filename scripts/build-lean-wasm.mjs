#!/usr/bin/env node
// Builds the native core (generated C + bridge) and Lean's runtime to a single
// WebAssembly module.
//
//   node scripts/build-lean-wasm.mjs [--jobs N] [--clean] [--verbose] [--profile] [--native [--m32]]
//
// `--profile` keeps function names and writes .cache/native/profile/tessella-core.names.wasm
// instead of the shipped module, so a CPU profile (node --cpu-prof) shows Lean function
// names. TESSELLA_WASM_FLAGS and TESSELLA_WASM_LINK_FLAGS add compiler and linker flags
// for experiments; they take part in the object cache key.
//
// `--native` builds the same runtime sources, shims, bridge, core and stdlib C
// with the host compiler into .cache/native/profile/smoke (a test driver), so the
// WebAssembly runtime configuration can be examined with native tools such as
// Valgrind. `--m32` makes it 32-bit like WebAssembly. It does not produce a
// WebAssembly module.
//
// Inputs, all pinned and verified:
//   * WASI SDK 34 (clang, wasm-ld, wasi-libc, libc++), downloaded to the cache.
//   * Lean v4.37.0-rc2 source: the runtime C++ and the pre-generated stdlib C
//     (stage0/stdlib), downloaded to the cache.
//   * The core's generated C, from `lake build Tessella.Native`.
// Output: generated/lean-native/tessella-core.wasm and its freshness fingerprint
// (both gitignored; see artifact-fingerprint.mjs).
import { createHash } from 'node:crypto';
import { execFileSync, spawn } from 'node:child_process';
import {
  createReadStream, createWriteStream, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync,
  renameSync, rmSync, statSync, writeFileSync,
} from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pipeline } from 'node:stream/promises';
import { Readable } from 'node:stream';
import { snapshotInputs, writeStamp } from './artifact-fingerprint.mjs';
import {
  buildCore, generatedC, leanPrefix, proofs, root,
} from './native-common.mjs';

const WASI_SDK = {
  name: 'wasi-sdk-34.0-x86_64-linux',
  url: 'https://github.com/WebAssembly/wasi-sdk/releases/download/wasi-sdk-34/wasi-sdk-34.0-x86_64-linux.tar.gz',
  sha256: 'b761e3a0721dbae9c09a0059e5fdb2bf917d1b4a8a7b430fb3b5aafb0984b2c4',
};
const LEAN_SOURCE = {
  tag: 'v4.37.0-rc2',
  commit: '97c12b4b3a30da846df0acb6ea9bedffa21428ea',
  url: 'https://github.com/leanprover/lean4/archive/refs/tags/v4.37.0-rc2.tar.gz',
};

const args = process.argv.slice(2);
const flag = (name) => args.includes(name);
const jobsIndex = args.indexOf('--jobs');
const JOBS = jobsIndex >= 0 ? Number(args[jobsIndex + 1])
  : Math.max(1, os.availableParallelism() - (process.env.CI ? 0 : 2));
const VERBOSE = flag('--verbose');
const NATIVE = flag('--native');
const M32 = NATIVE && flag('--m32');
const PROFILE = flag('--profile');
const extraCompileFlags = (process.env.TESSELLA_WASM_FLAGS ?? '').split(/\s+/).filter(Boolean);
const extraLinkFlags = (process.env.TESSELLA_WASM_LINK_FLAGS ?? '').split(/\s+/).filter(Boolean);
const cache = path.resolve(process.env.TESSELLA_NATIVE_CACHE ?? path.join(root, '.cache', 'native'));
const outDir = path.join(root, 'generated', 'lean-native');
const outWasm = PROFILE
  ? path.join(cache, 'profile', 'tessella-core.names.wasm')
  : path.join(outDir, 'tessella-core.wasm');

if (os.platform() !== 'linux' || os.arch() !== 'x64') {
  throw new Error('build-lean-wasm.mjs supports x86_64 Linux only (the pinned WASI SDK is x86_64 Linux).');
}
if (flag('--clean')) rmSync(path.join(cache, 'obj'), { recursive: true, force: true });

// ---------------------------------------------------------------- downloads

async function download(url, file, sha256) {
  if (existsSync(file)) return;
  console.log(`download ${url}`);
  mkdirSync(path.dirname(file), { recursive: true });
  const partial = `${file}.partial`;
  // Retry so a brief network hiccup does not fail the build.
  for (let attempt = 1; ; attempt++) {
    try {
      const response = await fetch(url, { redirect: 'follow' });
      if (!response.ok) throw new Error(`${url}: HTTP ${response.status}`);
      await pipeline(Readable.fromWeb(response.body), createWriteStream(partial));
      break;
    } catch (error) {
      if (attempt >= 3) throw error;
      console.log(`download attempt ${attempt} failed (${error.message}); retrying`);
      await new Promise((resolve) => setTimeout(resolve, attempt * 15000));
    }
  }
  if (sha256) {
    const hash = createHash('sha256');
    await pipeline(createReadStream(partial), hash);
    const actual = hash.digest('hex');
    if (actual !== sha256) {
      rmSync(partial);
      throw new Error(`${url}: sha256 ${actual} does not match pinned ${sha256}`);
    }
  }
  renameSync(partial, file);
}

async function ensureWasiSdk() {
  const dir = path.join(cache, 'wasi-sdk');
  if (existsSync(path.join(dir, 'bin', 'clang'))) return dir;
  const archive = path.join(cache, `${WASI_SDK.name}.tar.gz`);
  await download(WASI_SDK.url, archive, WASI_SDK.sha256);
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir, { recursive: true });
  execFileSync('tar', ['-xzf', archive, '-C', dir, '--strip-components=1']);
  return dir;
}

async function ensureLeanSource() {
  const dir = path.join(cache, `lean4-src-${LEAN_SOURCE.tag}`);
  if (existsSync(path.join(dir, 'src', 'runtime', 'object.cpp'))) return dir;
  const archive = path.join(cache, `lean4-${LEAN_SOURCE.tag}.tar.gz`);
  await download(LEAN_SOURCE.url, archive);
  const commit = execFileSync('sh', ['-c', `gzip -dc '${archive}' | git get-tar-commit-id`], {
    encoding: 'utf8',
  }).trim();
  if (commit !== LEAN_SOURCE.commit) {
    rmSync(archive);
    throw new Error(`Lean source commit ${commit} does not match pinned ${LEAN_SOURCE.commit}`);
  }
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir, { recursive: true });
  execFileSync('tar', ['-xzf', archive, '-C', dir, '--strip-components=1']);
  return dir;
}

// ------------------------------------------------------------- source lists

function walk(dir, predicate, found = []) {
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const file = path.join(dir, entry.name);
    if (entry.isDirectory()) walk(file, predicate, found);
    else if (predicate(file)) found.push(file);
  }
  return found;
}

/**
 * The pre-generated stdlib C files the core needs: every module reachable from
 * the core's module initializers (`initialize_Init`, `initialize_Std_...`),
 * found by following the initializer declarations in each file.
 */
function stdlibClosure(leanSrc, coreFiles) {
  const stdlib = path.join(leanSrc, 'stage0', 'stdlib');
  const files = [
    path.join(stdlib, 'Init.c'),
    path.join(stdlib, 'Std.c'),
    ...walk(path.join(stdlib, 'Init'), (f) => f.endsWith('.c')),
    ...walk(path.join(stdlib, 'Std'), (f) => f.endsWith('.c')),
  ];
  const definer = new Map();
  const imports = new Map();
  for (const file of files) {
    const source = readFileSync(file, 'utf8');
    const own = /LEAN_EXPORT lean_object\* (initialize_[A-Za-z0-9_]+)\(uint8_t builtin\)\s*\{/.exec(source);
    if (!own) continue;
    definer.set(own[1], file);
    imports.set(file, [...source.matchAll(/^lean_object\* (initialize_[A-Za-z0-9_]+)\(uint8_t builtin\);$/gm)]
      .map((m) => m[1]).filter((name) => name !== own[1]));
  }
  const needed = new Set();
  const queue = [];
  const request = (symbol) => {
    const file = definer.get(symbol);
    if (file && !needed.has(file)) { needed.add(file); queue.push(file); }
  };
  for (const file of coreFiles) {
    for (const m of readFileSync(file, 'utf8').matchAll(/initialize_((?:Init|Std)[A-Za-z0-9_]*)\(uint8_t builtin\)/g)) {
      request(`initialize_${m[1]}`);
    }
  }
  while (queue.length > 0) imports.get(queue.pop()).forEach(request);
  return [...needed].sort();
}

// ------------------------------------------------------------------ compile

function sha(text) {
  return createHash('sha256').update(text).digest('hex').slice(0, 12);
}

async function runPool(jobs, limit, work) {
  let next = 0;
  let failed = null;
  const workers = Array.from({ length: Math.min(limit, jobs.length) }, async () => {
    while (failed === null) {
      const index = next++;
      if (index >= jobs.length) return;
      try { await work(jobs[index], index); } catch (error) { failed ??= error; }
    }
  });
  await Promise.all(workers);
  if (failed) throw failed;
}

function exec(command, commandArgs) {
  return new Promise((resolve, reject) => {
    const child = spawn(command, commandArgs, { stdio: ['ignore', 'pipe', 'pipe'] });
    let output = '';
    child.stdout.on('data', (d) => { output += d; });
    child.stderr.on('data', (d) => { output += d; });
    child.on('error', reject);
    child.on('close', (code) => {
      if (code === 0) resolve(output);
      else reject(new Error(`${command} ${commandArgs.join(' ')}\n${output}`));
    });
  });
}

const sdk = await ensureWasiSdk();
const leanSrc = await ensureLeanSource();
const release = !NATIVE && !PROFILE;
const inputs = release ? snapshotInputs('wasm') : null;
buildCore();
const toolchain = leanPrefix();
// The native profiling build uses the system compiler (the Lean toolchain ships
// no C++ standard library headers).
const clang = NATIVE ? 'cc' : path.join(sdk, 'bin', 'clang');
const clangxx = NATIVE ? 'c++' : path.join(sdk, 'bin', 'clang++');
const target = NATIVE ? (M32 ? ['-m32', '-msse2', '-mfpmath=sse'] : []) : ['--target=wasm32-wasip1'];
const opt = (level) => (NATIVE ? ['-O1', '-g'] : [level]);

// Stamped releases reuse the pinned toolchain downloads, not the mtime-based
// object cache shared by profiling builds and potentially other worktrees.
const workDir = release ? mkdtempSync(path.join(cache, 'release-')) : cache;
if (release) process.once('exit', () => rmSync(workDir, { recursive: true, force: true }));

// The installed Lean headers enable mimalloc, which a WebAssembly build does not
// vendor; this overlay config selects Lean's own small allocator instead.
const overlay = path.join(workDir, 'overlay');
mkdirSync(path.join(overlay, 'lean'), { recursive: true });
writeFileSync(path.join(overlay, 'lean', 'config.h'),
  '#pragma once\n#include <lean/version.h>\n\n#define LEAN_IS_STAGE0 0\n');
writeFileSync(path.join(overlay, 'githash.h'),
  `#pragma once\n#define LEAN_GITHASH "${LEAN_SOURCE.commit}"\n`);

const common = [
  ...target, ...extraCompileFlags, '-DNDEBUG', '-DLEAN_BUILD_TYPE=Release',
  '-ffunction-sections', '-fdata-sections',
  `-I${overlay}`, `-I${path.join(leanSrc, 'src', 'include')}`,
  `-I${path.join(toolchain, 'include')}`, `-I${path.join(leanSrc, 'src')}`,
];
// object.cpp's lazy-constant providers use atomic waits. Compiling it with its
// own definitions renamed leaves them unused, and shims.cpp defines the real
// lean_*_once_cold symbols single-threaded.
const onceRenames = ['obj', 'uint8', 'uint16', 'uint32', 'uint64', 'usize', 'float32', 'float']
  .map((type) => `-Dlean_${type}_once_cold=tessella_upstream_${type}_once_cold`);

// The single-threaded build of thread.h uses std::adopt_lock_t without including
// the header that defines it.
const cxxFlags = ['-std=c++20', '-include', 'mutex'];

const runtimeCpp = ['alloc', 'apply', 'exception', 'hash', 'mpn', 'mpz', 'object', 'object_ref', 'platform', 'utf8']
  .map((name) => path.join(leanSrc, 'src', 'runtime', `${name}.cpp`));
const coreC = generatedC();
const stdlibC = stdlibClosure(leanSrc, coreC);

const jobs = [
  ...runtimeCpp.map((src) => ({
    src, compiler: clangxx, kind: 'runtime',
    flags: [...common, ...opt('-O3'), ...cxxFlags, ...(src.endsWith('object.cpp') ? onceRenames : [])],
  })),
  { src: path.join(root, 'native', 'shims.cpp'), compiler: clangxx, kind: 'shims',
    flags: [...common, ...opt('-O3'), ...cxxFlags] },
  { src: path.join(root, 'native', 'bridge.c'), compiler: clang, kind: 'bridge',
    flags: [...common, ...opt('-O3'), '-std=c11'] },
  ...coreC.map((src) => ({ src, compiler: clang, kind: 'core', flags: [...common, ...opt('-O3'), '-std=c11'] })),
  ...stdlibC.map((src) => ({ src, compiler: clang, kind: 'stdlib', flags: [...common, ...opt('-O2'), '-std=c11'] })),
];

const objDir = path.join(workDir, NATIVE ? (M32 ? 'obj-native32' : 'obj-native') : 'obj');
for (const job of jobs) {
  const relative = path.relative(job.src.startsWith(leanSrc) ? leanSrc : root, job.src);
  const stamp = sha([job.compiler, ...job.flags].join('\0'));
  job.obj = path.join(objDir, stamp, `${relative.replaceAll(path.sep, '__')}.o`);
}

const stale = jobs.filter((job) =>
  !existsSync(job.obj) || statSync(job.obj).mtimeMs < statSync(job.src).mtimeMs);
console.log(`${jobs.length} objects (${stale.length} to compile, ${JOBS} jobs): ` +
  `${runtimeCpp.length} runtime, ${coreC.length} core, ${stdlibC.length} stdlib`);
const started = Date.now();
let done = 0;
await runPool(stale, JOBS, async (job) => {
  mkdirSync(path.dirname(job.obj), { recursive: true });
  const output = await exec(job.compiler, [...job.flags, '-c', job.src, '-o', `${job.obj}.tmp`]);
  renameSync(`${job.obj}.tmp`, job.obj);
  done++;
  if (VERBOSE && output.trim()) console.log(output.trim());
  if (done % 50 === 0 || done === stale.length) {
    console.log(`  compiled ${done}/${stale.length} (${((Date.now() - started) / 1000).toFixed(0)} s)`);
  }
});

// --------------------------------------------------------------------- link

if (NATIVE) {
  const profile = path.join(cache, M32 ? 'profile32' : 'profile');
  mkdirSync(profile, { recursive: true });
  const driver = path.join(profile, 'smoke_main.o');
  await exec('cc', [...target, '-c', '-g', '-O1', path.join(root, 'native', 'smoke.c'), '-o', driver]);
  const smoke = path.join(profile, 'smoke');
  console.log('link (native)');
  await exec(clangxx, [...target, '-o', smoke, '-Wl,--gc-sections', ...jobs.map((job) => job.obj), driver, '-lm']);
  console.log(`wrote ${path.relative(root, smoke)}`);
  process.exit(0);
}

mkdirSync(path.dirname(outWasm), { recursive: true });
const rsp = path.join(workDir, 'link.rsp');
writeFileSync(rsp, jobs.map((job) => job.obj).join('\n'));
console.log('link');
const linkOutput = await exec(clangxx, [
  '--target=wasm32-wasip1', '-mexec-model=reactor', '-O3',
  '-Wl,--gc-sections', '-Wl,--error-limit=0', ...(PROFILE ? [] : ['-Wl,--strip-all']),
  '-Wl,-z,stack-size=1048576', '-Wl,--export=_initialize', ...extraLinkFlags,
  `@${rsp}`, '-o', outWasm,
]);
if (linkOutput.trim()) console.log(linkOutput.trim());
if (!PROFILE) {
  const optimized = `${outWasm}.oz.tmp`;
  execFileSync(path.join(root, 'node_modules', '.bin', 'wasm-opt'), ['-Oz', outWasm, '-o', optimized]);
  renameSync(optimized, outWasm);
  console.log('post-link wasm-opt -Oz');
}
const size = statSync(outWasm).size;
console.log(`wrote ${path.relative(root, outWasm)} (${(size / 1024).toFixed(0)} KiB)`);
if (release) writeStamp('wasm', inputs);
