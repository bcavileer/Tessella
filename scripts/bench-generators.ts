// Compare the same Lean generators compiled natively and to WebAssembly.
// Run with `node scripts/bench-generators.mjs [--iterations N]` after building
// `bench_native` and `tessella-core.wasm`.
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, writeFileSync } from 'node:fs';
import path from 'node:path';
import { Bounds } from '../client/src/lib/tilings/geometry';
import { initializeNativeCore, NativeCore } from '../client/src/lib/native/lean-native';
import { useNativeNodeHost } from '../client/src/lib/native/lean-native-node';
import { planPenroseCoreRequest } from '../client/src/lib/tilings/penrose-planning';

const root = process.env.TESSELLA_ROOT ?? process.cwd();
const exe = path.join(root, 'proofs', '.lake', 'build', 'bin', 'bench_native');
const iterationsArg = process.argv.indexOf('--iterations');
const ITERATIONS = iterationsArg > 0 ? Number(process.argv[iterationsArg + 1]) : 30;
const WARMUPS = 20;

if (!Number.isInteger(ITERATIONS) || ITERATIONS < 1) {
  throw new RangeError('--iterations must be a positive integer.');
}

function bits(value: number): string {
  return new BigUint64Array(new Float64Array([value]).buffer)[0].toString();
}

function centered(width: number, height: number): Bounds {
  return { minX: -width / 2, minY: -height / 2, maxX: width / 2, maxY: height / 2 };
}

function median(values: number[]): number {
  const sorted = [...values].sort((a, b) => a - b);
  return sorted[Math.floor(sorted.length / 2)];
}

function timeWasm(run: () => Float64Array, warmups = WARMUPS): number {
  for (let i = 0; i < warmups; i++) run();
  const samples: number[] = [];
  for (let i = 0; i < ITERATIONS; i++) {
    const start = performance.now();
    run();
    samples.push(performance.now() - start);
  }
  return median(samples);
}

function runNative(args: string[]): Record<string, number | string> {
  return JSON.parse(execFileSync(exe, args, { encoding: 'utf8' }));
}

function countTiles(values: Float64Array): { tiles: number; halves: number } {
  let tiles = 0;
  let halves = 0;
  for (let offset = 0; offset < values.length;) {
    const vertices = values[offset + 1];
    tiles++;
    halves += vertices === 4 ? 2 : 1;
    offset += 2 + 2 * vertices;
  }
  return { tiles, halves };
}

interface Row {
  name: string;
  leanHalves?: number;
  wasmHalves?: number;
  leanTiles: number;
  wasmTiles: number;
  leanMs: number;
  wasmMs: number;
  phases?: Record<string, number>;
}

const rows: Row[] = [];
const TILE_SIZE = 40;
const DETAIL = 4;

if (!existsSync(exe)) {
  throw new Error(`Missing ${exe}; run: cd proofs && lake build bench_native`);
}

useNativeNodeHost();
const loadStart = performance.now();
const wasm: NativeCore = await initializeNativeCore();
const wasmLoadMs = performance.now() - loadStart;
let wasmColdMs = Number.NaN;

for (const [width, height] of [
  [400, 300], [800, 600], [1600, 1200], [2400, 1800], [3200, 2400],
] as const) {
  const bounds = centered(width, height);
  const request = planPenroseCoreRequest(
    bounds,
    TILE_SIZE,
    { penroseType: 'P2', iterations: DETAIL },
    'P2',
  );
  const { plan, rotationSteps, unitBounds } = request;
  const lean = runNative([
    'p2', String(ITERATIONS), bits(plan.radius), String(rotationSteps), String(plan.steps),
    bits(unitBounds.minX), bits(unitBounds.minY), bits(unitBounds.maxX), bits(unitBounds.maxY),
  ]);
  const wasmCall = () => wasm.penroseP2(
    plan.radius, rotationSteps, plan.steps,
    unitBounds.minX, unitBounds.minY, unitBounds.maxX, unitBounds.maxY,
  );
  if (Number.isNaN(wasmColdMs)) {
    const start = performance.now();
    wasmCall();
    wasmColdMs = performance.now() - start;
  }
  let wasmCounts = countTiles(wasmCall());
  const wasmMs = timeWasm(() => {
    const result = wasmCall();
    wasmCounts = countTiles(result);
    return result;
  });
  rows.push({
    name: `P2 ${width}x${height} (steps ${plan.steps})`,
    leanHalves: Number(lean.halves),
    wasmHalves: wasmCounts.halves,
    leanTiles: Number(lean.tiles),
    wasmTiles: wasmCounts.tiles,
    leanMs: Number(lean.totalMs),
    wasmMs,
    phases: {
      subdivide: Number(lean.subdivideMs),
      merge: Number(lean.mergeMs),
      floats: Number(lean.floatsMs),
    },
  });
}

for (const [width, height] of [[800, 600], [1920, 1080], [3840, 2160]] as const) {
  const bounds = centered(width, height);
  const tileSize = 30;
  const lean = runNative([
    'periodic', String(ITERATIONS), '9', '0', bits(1),
    bits(bounds.minX), bits(bounds.minY), bits(bounds.maxX), bits(bounds.maxY),
    bits(tileSize), '250000',
  ]);
  const wasmCall = () => wasm.periodic(
    9, 0, 1, bounds.minX, bounds.minY, bounds.maxX, bounds.maxY, tileSize,
  );
  let wasmCounts = countTiles(wasmCall());
  const wasmMs = timeWasm(() => {
    const result = wasmCall();
    wasmCounts = countTiles(result);
    return result;
  });
  rows.push({
    name: `3.4.6.4 ${width}x${height}`,
    leanTiles: Number(lean.tiles),
    wasmTiles: wasmCounts.tiles,
    leanMs: Number(lean.totalMs),
    wasmMs,
  });
}

for (const [width, height] of [[800, 600], [1920, 1080], [3840, 2160]] as const) {
  const { minX, minY, maxX, maxY } = centered(width, height);
  const tileSize = 40;
  for (const construction of ['multigrid', 'window'] as const) {
    const lean = runNative([
      'ammann', construction, String(ITERATIONS), bits(minX), bits(minY), bits(maxX), bits(maxY), bits(tileSize),
    ]);
    const wasmCall = () => construction === 'window'
      ? wasm.ammannBeenkerWindow(minX, minY, maxX, maxY, tileSize, 1801, 2204, 3403, 2602)
      : wasm.ammannBeenker(minX, minY, maxX, maxY, tileSize);
    let wasmCounts = countTiles(wasmCall());
    const wasmMs = timeWasm(() => {
      const result = wasmCall();
      wasmCounts = countTiles(result);
      return result;
    });
    rows.push({
      name: `AB ${construction} ${width}x${height}`,
      leanTiles: Number(lean.tiles),
      wasmTiles: wasmCounts.tiles,
      leanMs: Number(lean.totalMs),
      wasmMs,
    });
  }
}

const f = (value: number) => value.toFixed(value < 10 ? 3 : 1);
const ratio = (value: number, base: number) => `${(value / base).toFixed(1)}x`;
console.log(`iterations=${ITERATIONS} warmups(wasm)=${WARMUPS} node=${process.version}`);
console.log('Timings are medians. Native Lean and WebAssembly both run the same Lean generator.');
console.log('WebAssembly timings include copying flat results out of linear memory and record counting.');
console.log(`WebAssembly module: load+init ${f(wasmLoadMs)} ms, first generation ${f(wasmColdMs)} ms.\n`);
console.log(
  'case'.padEnd(34) + 'halves Lean/Wasm'.padEnd(20) + 'tiles Lean/Wasm'.padEnd(20) +
  'native ms'.padStart(11) + 'wasm ms'.padStart(10) + 'wasm/native'.padStart(13),
);
for (const row of rows) {
  const halves = row.leanHalves === undefined ? '' : `${row.leanHalves}/${row.wasmHalves}`;
  console.log(
    row.name.padEnd(34) + halves.padEnd(20) +
    `${row.leanTiles}/${row.wasmTiles}`.padEnd(20) +
    f(row.leanMs).padStart(11) + f(row.wasmMs).padStart(10) +
    ratio(row.wasmMs, row.leanMs).padStart(13),
  );
  if (row.phases) {
    const { subdivide, merge, floats } = row.phases;
    console.log(
      `   native phases: subdivide ${f(subdivide)} ms, merge ${f(merge)} ms, floats ${f(floats)} ms`,
    );
  }
}

const out = path.join(root, 'tmp', 'bench-results');
mkdirSync(out, { recursive: true });
const file = path.join(out, `generators-native-${new Date().toISOString().replace(/[:.]/g, '-')}.json`);
writeFileSync(file, JSON.stringify({
  iterations: ITERATIONS, node: process.version, wasmLoadMs, wasmColdMs, rows,
}, null, 2));
console.log(`\nSaved ${path.relative(root, file)}`);
