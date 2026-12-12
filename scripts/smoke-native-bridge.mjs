#!/usr/bin/env node
// Builds the native core's generated C plus native/bridge.c into a test program
// with Lean's own toolchain, runs it, and compares its output with the Lean
// benchmark executable (`bench_native`) on the same inputs: float count, tile
// count and coordinate checksum. No WebAssembly involved.
import { mkdtempSync, rmSync } from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {
  buildCore, compileC, generatedC, leanPrefix, proofs, root, run,
} from './native-common.mjs';

const bits = (value) =>
  new BigUint64Array(new Float64Array([value]).buffer)[0].toString();

buildCore();
const work = mkdtempSync(path.join(os.tmpdir(), 'tessella-native-smoke-'));
try {
  const prefix = leanPrefix();
  const objects = compileC(
    [...generatedC(), path.join(root, 'native', 'bridge.c')],
    work,
  );
  // The test driver only needs libc, so it is compiled with the system compiler.
  const driver = path.join(work, 'smoke_main.o');
  run('cc', ['-c', '-O2', path.join(root, 'native', 'smoke.c'), '-o', driver]);
  const smoke = path.join(work, 'smoke');
  run(path.join(prefix, 'bin', 'leanc'), [
    '-o', smoke, ...objects, driver,
    '-lStd', '-lInit', '-lleanrt', '-lgmp', '-lpthread', '-ldl', '-lm',
  ]);

  const bench = path.join(proofs, '.lake', 'build', 'bin', 'bench_native');
  const cases = [
    {
      name: 'periodic rhombitrihexagonal 1920x1080',
      native: ['periodic', '9', '0', '1', '-960', '-540', '960', '540', '30', '250000'],
      bench: ['periodic', '1', '9', '0', bits(1), ...[-960, -540, 960, 540, 30].map(bits), '250000'],
    },
    {
      name: 'p2 depth 7',
      native: ['p2', '1000', '0', '7', '-0.3', '-0.3', '0.3', '0.3'],
      bench: ['p2', '1', bits(1000), '0', '7', ...[-0.3, -0.3, 0.3, 0.3].map(bits)],
    },
    {
      name: 'p2 depth 9 rotated',
      native: ['p2', '1618.25', '1', '9', '-0.4', '-0.4', '0.4', '0.4'],
      bench: ['p2', '1', bits(1618.25), '1', '9', ...[-0.4, -0.4, 0.4, 0.4].map(bits)],
    },
    {
      name: 'p3 depth 7',
      native: ['p3', '1000', '0', '7', '-0.3', '-0.3', '0.3', '0.3'],
      bench: ['p3', '1', bits(1000), '0', '7', ...[-0.3, -0.3, 0.3, 0.3].map(bits)],
    },
    {
      name: 'p3 depth 9 rotated',
      native: ['p3', '1618.25', '1', '9', '-0.4', '-0.4', '0.4', '0.4'],
      bench: ['p3', '1', bits(1618.25), '1', '9', ...[-0.4, -0.4, 0.4, 0.4].map(bits)],
    },
  ];

  let failed = false;
  for (const testCase of cases) {
    const actual = JSON.parse(run(smoke, testCase.native));
    const expected = JSON.parse(run(bench, testCase.bench));
    const sizesMatch = actual.floats === expected.floats && actual.tiles === expected.tiles;
    const scale = Math.max(1, Math.abs(expected.checksum));
    const checksumMatches = Math.abs(actual.checksum - expected.checksum) <= 1e-9 * scale;
    const ok = sizesMatch && checksumMatches;
    failed ||= !ok;
    console.log(
      `${ok ? 'ok  ' : 'FAIL'} ${testCase.name}: floats ${actual.floats}/${expected.floats}, ` +
      `tiles ${actual.tiles}/${expected.tiles}, ` +
      `checksum ${actual.checksum.toFixed(6)}/${expected.checksum}`,
    );
  }

  for (const [id, variant, param] of [
    [0, 0, 1], [1, 0, 1], [1, 1, 1], [1, 2, 1], [2, 0, 1], [2, 1, 1],
    [3, 0, 0], [3, 0, 0.5], [3, 0, 1], [4, 0, 1], [5, 0, 1],
    [6, 0, 1], [6, 1, 1], [7, 0, 1], [8, 0, 1], [8, 1, 1], [9, 0, 1],
    [10, 0, 1],
  ]) {
    const actual = JSON.parse(run(smoke, [
      'periodic', String(id), String(variant), String(param), '-100', '-80', '100', '80', '30', '50000',
    ]));
    const ok = actual.floats > 0 && actual.tiles > 0 && Number.isFinite(actual.checksum);
    failed ||= !ok;
    console.log(`${ok ? 'ok  ' : 'FAIL'} periodic ${id}/${variant}/${param}: tiles ${actual.tiles}`);
  }

  for (const args of [
    ['-100', '-80', '100', '80', '30'],
    ['100000', '-100000', '100120', '-99910', '30'],
  ]) {
    const actual = JSON.parse(run(smoke, ['ammann', ...args]));
    const ok = actual.floats > 0 && actual.tiles > 0 && Number.isFinite(actual.checksum);
    failed ||= !ok;
    console.log(`${ok ? 'ok  ' : 'FAIL'} ammann ${args.join(' ')}: tiles ${actual.tiles}`);
  }
  for (const args of [
    ['40', '4', '-300', '-300', '300', '300'],
    ['30', '5', '400', '-200', '600', '0'],
  ]) {
    const actual = JSON.parse(run(smoke, ['p1', ...args]));
    const ok = actual.floats > 0 && actual.tiles > 0 && Number.isFinite(actual.checksum);
    failed ||= !ok;
    console.log(`${ok ? 'ok  ' : 'FAIL'} p1 ${args.join(' ')}: tiles ${actual.tiles}`);
  }
  for (const args of [
    ['0', '4', '-1', '-1', '1', '1'],
    ['40', '0', '-1', '-1', '1', '1'],
    ['40', '25', '-1', '-1', '1', '1'],
    ['40', '1.5', '-1', '-1', '1', '1'],
    ['nan', '4', '-1', '-1', '1', '1'],
    ['40', '4', '1', '1', '-1', '-1'],
  ]) {
    const actual = JSON.parse(run(smoke, ['p1', ...args]));
    const ok = actual.floats === -2;
    failed ||= !ok;
    console.log(`${ok ? 'ok  ' : 'FAIL'} refuses p1 ${args.join(' ')}: status ${actual.floats}`);
  }
  for (const args of [
    ['nan', '-1', '1', '1', '30'],
    ['1', '1', '-1', '-1', '30'],
    ['-1', '-1', '1', '1', '0'],
    ['1e30', '0', '1e30', '1', '30'],
    ['-1000000', '-1000000', '1000000', '1000000', '1'],
  ]) {
    const actual = JSON.parse(run(smoke, ['ammann', ...args], { timeout: 60_000 }));
    const ok = actual.floats === -2;
    failed ||= !ok;
    console.log(`${ok ? 'ok  ' : 'FAIL'} refuses ammann ${args.join(' ')}: status ${actual.floats}`);
  }

  for (const args of [
    ['11', '0', '1', '-1', '-1', '1', '1', '30'],
    ['0.5', '0', '1', '-1', '-1', '1', '1', '30'],
    ['3', '0', '-0.1', '-1', '-1', '1', '1', '30'],
    ['0', '0', '1', 'nan', '-1', '1', '1', '30'],
    ['0', '0', '1', '-1000000', '-1000000', '1000000', '1000000', '1'],
  ]) {
    const actual = JSON.parse(run(smoke, ['periodic', ...args, '50000'], { timeout: 60_000 }));
    const ok = actual.floats === -2;
    failed ||= !ok;
    console.log(`${ok ? 'ok  ' : 'FAIL'} refuses periodic ${args.join(' ')}: status ${actual.floats}`);
  }

  // Inputs the core must refuse quickly: a hang or an out-of-memory abort here
  // is a failure.
  const refused = [
    ['periodic NaN bounds', ['periodic', '9', '0', '1', 'nan', '0', '10', '10', '30', '250000']],
    ['periodic infinite bounds', ['periodic', '9', '0', '1', '-inf', '-inf', 'inf', 'inf', '30', '250000']],
    ['periodic enormous finite bounds', ['periodic', '9', '0', '1', '1e30', '1e30', '1e31', '1e31', '30', '250000']],
    ['periodic tiny tile size', ['periodic', '9', '0', '1', '-960', '-540', '960', '540', '0.000001', '250000']],
    ['periodic inverted bounds', ['periodic', '9', '0', '1', '10', '10', '-10', '-10', '30', '250000']],
    ['periodic zero tile size', ['periodic', '9', '0', '1', '-960', '-540', '960', '540', '0', '250000']],
    ['p2 NaN scale', ['p2', 'nan', '0', '7', '-0.3', '-0.3', '0.3', '0.3']],
    ['p2 infinite box', ['p2', '1000', '0', '12', '-inf', '-inf', 'inf', 'inf']],
    ['p2 enormous finite box', ['p2', '1000', '0', '16', '-1e300', '-1e300', '1e300', '1e300']],
    ['p2 depth above the cap', ['p2', '1000', '0', '49', '-0.3', '-0.3', '0.3', '0.3']],
    ['p2 fractional depth', ['p2', '1000', '0', '3.5', '-0.3', '-0.3', '0.3', '0.3']],
    ['p2 negative depth', ['p2', '1000', '0', '-1', '-0.3', '-0.3', '0.3', '0.3']],
    ['p2 fractional rotation step', ['p2', '1000', '0.5', '7', '-0.3', '-0.3', '0.3', '0.3']],
    ['p2 rotation step above 9', ['p2', '1000', '10', '7', '-0.3', '-0.3', '0.3', '0.3']],
    ['p2 negative rotation step', ['p2', '1000', '-1', '7', '-0.3', '-0.3', '0.3', '0.3']],
    ['p2 inverted box', ['p2', '1000', '0', '7', '0.3', '0.3', '-0.3', '-0.3']],
    ['p3 fractional depth', ['p3', '1000', '0', '3.5', '-0.3', '-0.3', '0.3', '0.3']],
    ['p3 depth above the cap', ['p3', '1000', '0', '49', '-0.3', '-0.3', '0.3', '0.3']],
    ['p3 rotation step above 9', ['p3', '1000', '10', '7', '-0.3', '-0.3', '0.3', '0.3']],
  ];
  for (const [name, args] of refused) {
    let ok = false;
    let detail = '';
    try {
      const actual = JSON.parse(run(smoke, args, { timeout: 60_000 }));
      ok = actual.floats === -2;
      detail = `floats ${actual.floats}`;
    } catch (error) {
      detail = error.killed ? 'timed out' : String(error.message).split('\n')[0];
    }
    failed ||= !ok;
    console.log(`${ok ? 'ok  ' : 'FAIL'} refuses ${name}: ${detail}`);
  }
  if (failed) process.exitCode = 1;
} finally {
  rmSync(work, { recursive: true, force: true });
}
