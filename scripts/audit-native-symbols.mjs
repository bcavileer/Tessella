#!/usr/bin/env node
// Audits the symbols the native core's generated C needs from outside itself.
//
// It compiles the core's C with leanc, then follows undefined symbols through
// Lean's own static libraries (libleanrt, libInit, libStd, libleancpp), whose
// archives it unpacks itself because member names repeat. The result is the
// exact set of runtime objects and stdlib modules a WebAssembly build must
// compile, and the symbols left for libc and friends.
//
//   node scripts/audit-native-symbols.mjs [--json FILE]
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {
  buildCore, compileC, coreModules, generatedC, leanPrefix, root, run,
} from './native-common.mjs';

const ARCHIVES = ['libleanrt.a', 'libInit.a', 'libStd.a', 'libleancpp.a'];

// Runtime objects that can exist in a WebAssembly build: the ones Lean VIR
// compiles (its build script lists alloc, apply, exception, hash, mpn, mpz,
// object, object_ref, platform, utf8; mpn.cpp only exists in non-GMP builds).
// Everything else in libleanrt (threads, sockets, libuv, processes, ...) needs
// a shim or must be avoided.
const WASM_RUNTIME = new Set([
  'alloc.cpp.o', 'apply.cpp.o', 'exception.cpp.o', 'hash.cpp.o', 'mpz.cpp.o',
  'object.cpp.o', 'object_ref.cpp.o', 'platform.cpp.o', 'utf8.cpp.o',
]);

/** Members of a System V / GNU `ar` archive, in order. */
function readArchive(file) {
  const data = readFileSync(file);
  if (data.subarray(0, 8).toString('latin1') !== '!<arch>\n') {
    throw new Error(`${file} is not an ar archive`);
  }
  const members = [];
  let longNames = Buffer.alloc(0);
  let offset = 8;
  while (offset + 60 <= data.length) {
    const header = data.subarray(offset, offset + 60).toString('latin1');
    let name = header.slice(0, 16).trim();
    const size = Number(header.slice(48, 58).trim());
    let start = offset + 60;
    let length = size;
    if (name.startsWith('#1/')) { // BSD: name stored at the start of the data
      const nameLength = Number(name.slice(3));
      name = data.subarray(start, start + nameLength).toString('latin1').replace(/\0+$/, '');
      start += nameLength;
      length -= nameLength;
    }
    const bytes = data.subarray(start, start + length);
    if (name === '/' || name === '/SYM64/' || name === '__.SYMDEF') {
      // symbol table: skip
    } else if (name === '//') {
      longNames = bytes;
    } else {
      if (/^\/\d+$/.test(name)) {
        const from = Number(name.slice(1));
        name = longNames.subarray(from, longNames.indexOf(0x0a, from)).toString('latin1');
      }
      members.push({ name: name.replace(/\/$/, ''), bytes });
    }
    offset += 60 + size + (size % 2);
  }
  return members;
}

/** Defined and undefined global symbols of one object file. */
function symbols(objectFile) {
  const defined = new Set();
  const undefinedSymbols = new Set();
  for (const line of run('nm', ['-g', '-P', objectFile]).split('\n')) {
    const [name, type] = line.split(' ');
    if (!name || !type) continue;
    if (type === 'U' || type === 'w' || type === 'v') undefinedSymbols.add(name);
    else defined.add(name);
  }
  return { defined, undefined: undefinedSymbols };
}

function moduleName(archive, member, defined) {
  if (archive === 'libInit.a' || archive === 'libStd.a') {
    for (const symbol of defined) {
      const match = /^initialize_((?:Init|Std|Lean)(?:_\w+)?)$/.exec(symbol);
      if (match) return match[1].replaceAll('_', '.');
    }
  }
  return member.name;
}

const jsonIndex = process.argv.indexOf('--json');
const jsonOut = jsonIndex > 0 ? process.argv[jsonIndex + 1] : undefined;

buildCore();
const work = mkdtempSync(path.join(os.tmpdir(), 'tessella-native-audit-'));
try {
  const prefix = leanPrefix();

  // The core's own objects.
  const coreObjects = compileC(generatedC(), path.join(work, 'core'));
  const ours = { defined: new Set(), undefined: new Set() };
  for (const object of coreObjects) {
    const { defined, undefined: needed } = symbols(object);
    defined.forEach((s) => ours.defined.add(s));
    needed.forEach((s) => ours.undefined.add(s));
  }
  const direct = [...ours.undefined].filter((s) => !ours.defined.has(s)).sort();

  // Lean's libraries, member by member.
  const members = [];
  for (const archive of ARCHIVES) {
    const dir = path.join(work, archive);
    mkdirSync(dir);
    readArchive(path.join(prefix, 'lib', 'lean', archive)).forEach((member, index) => {
      const file = path.join(dir, `${index}.o`);
      writeFileSync(file, member.bytes);
      const { defined, undefined: needed } = symbols(file);
      members.push({
        id: members.length,
        archive,
        name: moduleName(archive, member, defined),
        defined,
        undefined: needed,
      });
    });
  }
  const definer = new Map();
  for (const member of members) {
    for (const symbol of member.defined) {
      if (!definer.has(symbol)) definer.set(symbol, member.id);
    }
  }

  // Direct providers, then the transitive closure. `skip` lists symbols whose
  // references are ignored, to separate what the code calls from what the
  // generated module initializers drag in.
  const directProviders = {};
  const closure = (skip, blocked = () => false) => {
    const needed = new Set();
    const unresolved = new Set();
    const shimmed = new Map();
    const queue = [];
    const request = (symbol, isDirect) => {
      if (ours.defined.has(symbol) || skip.has(symbol)) return;
      const id = definer.get(symbol);
      if (id === undefined) { unresolved.add(symbol); return; }
      if (blocked(members[id])) { shimmed.set(symbol, members[id].name); return; }
      if (isDirect && skip.size === 0) (directProviders[members[id].archive] ??= []).push(symbol);
      if (!needed.has(id)) { needed.add(id); queue.push(id); }
    };
    direct.forEach((symbol) => request(symbol, true));
    while (queue.length > 0) {
      members[queue.pop()].undefined.forEach((symbol) => request(symbol, false));
    }
    return { needed, unresolved, shimmed };
  };
  const { needed, unresolved } = closure(new Set());
  // Without the umbrella initializers: only the modules the code's own symbols
  // reach, plus the import chains their initializers follow.
  const trimmed = closure(new Set(['initialize_Init', 'runtime_initialize_Init']));
  // The shape of a WebAssembly build: full initializers, but only the runtime
  // objects above. Symbols from the others must be shimmed.
  const wasm = closure(
    new Set(),
    (member) => member.archive === 'libleanrt.a' && !WASM_RUNTIME.has(member.name),
  );

  const report = {
    coreModules: coreModules(),
    coreDefined: ours.defined.size,
    directExternalSymbols: direct.length,
    directByArchive: Object.fromEntries(
      Object.entries(directProviders).map(([archive, list]) => [archive, list.sort()]),
    ),
    required: Object.fromEntries(ARCHIVES.map((archive) => {
      const all = members.filter((member) => member.archive === archive);
      const used = all.filter((member) => needed.has(member.id));
      return [archive, { used: used.length, total: all.length, members: used.map((m) => m.name).sort() }];
    })),
    unresolved: [...unresolved].sort(),
    wasmShape: {
      runtimeObjects: [...WASM_RUNTIME].sort(),
      needsShim: Object.fromEntries([...wasm.shimmed].sort()),
      unresolvedForWasi: [...wasm.unresolved].filter((s) => !s.startsWith('__gmp')).sort(),
    },
    withoutUmbrellaInit: Object.fromEntries(ARCHIVES.map((archive) => {
      const all = members.filter((member) => member.archive === archive);
      const used = all.filter((member) => trimmed.needed.has(member.id));
      return [archive, { used: used.length, total: all.length }];
    })),
  };

  console.log(`Core modules: ${report.coreModules.join(', ')}`);
  console.log(`Core defines ${report.coreDefined} symbols and needs ${report.directExternalSymbols} external ones.\n`);
  for (const archive of ARCHIVES) {
    const entry = report.required[archive];
    const direct = (report.directByArchive[archive] ?? []).length;
    console.log(`${archive.padEnd(14)} ${String(entry.used).padStart(4)} of ${String(entry.total).padStart(4)} members needed (${direct} symbols referenced directly)`);
  }
  const trimmedLine = ARCHIVES.slice(1, 3).map((archive) =>
    `${archive} ${report.withoutUmbrellaInit[archive].used}`).join(', ');
  console.log(`\nIf initialize_Init were not called, the closure shrinks to: ${trimmedLine} members.`);
  console.log('(The generated module initializers call initialize_Init, which initializes every');
  console.log('Init module; the functions the core actually uses are a small subset.)');
  const shim = report.wasmShape.needsShim;
  const byMember = {};
  for (const [symbol, member] of Object.entries(shim)) (byMember[member] ??= []).push(symbol);
  console.log(`\nWebAssembly shape: runtime limited to ${[...WASM_RUNTIME].join(', ')}.`);
  console.log(`Symbols the core reaches in other libleanrt objects, which need a shim: ${Object.keys(shim).length}`);
  for (const [member, list] of Object.entries(byMember)) {
    console.log(`  ${member}: ${list.join(' ')}`);
  }
  console.log(`Remaining symbols for wasi-libc / libc++abi: ${report.wasmShape.unresolvedForWasi.length}`);
  console.log(`  ${report.wasmShape.unresolvedForWasi.join(' ')}`);
  console.log(`\nUnresolved after closure (libc, libm, libgmp, C++ runtime, ...): ${report.unresolved.length}`);
  const groups = {};
  for (const symbol of report.unresolved) {
    const key = symbol.startsWith('__gmp') ? 'gmp'
      : symbol.startsWith('_Z') ? 'c++ (mangled)'
      : symbol.startsWith('lean_') || symbol.startsWith('l_') ? 'lean (unexpected)'
      : 'libc/libm/other';
    (groups[key] ??= []).push(symbol);
  }
  for (const [group, list] of Object.entries(groups)) {
    console.log(`  ${group}: ${list.length}`);
    console.log(`    ${list.slice(0, 40).join(' ')}${list.length > 40 ? ' ...' : ''}`);
  }
  if (report.required['libleancpp.a'].used > 0) {
    console.log('\nWARNING: the closure reaches libleancpp.a (compiler/kernel C++), which a');
    console.log('minimal WebAssembly build should avoid. Members:');
    console.log(`  ${report.required['libleancpp.a'].members.join(' ')}`);
  }
  if (jsonOut) {
    writeFileSync(path.resolve(root, jsonOut), JSON.stringify(report, null, 2));
    console.log(`\nWrote ${jsonOut}`);
  }
} finally {
  rmSync(work, { recursive: true, force: true });
}
