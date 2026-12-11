// Native-baseline benchmark: TypeScript generators (in this process) against
// the exact Lean generators compiled natively (`bench_native`). Run with
// `node scripts/bench-generators.mjs [--iterations N]`; build the executable
// first with `cd proofs && lake build bench_native`.
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, writeFileSync } from 'node:fs';
import path from 'node:path';
import { Bounds } from '../client/src/lib/tilings/geometry';
import {
  generatePenrose,
  generatePenroseHalves,
  planPenroseSubdivision,
} from '../client/src/lib/tilings/penrose';
import { generateRhombitrihexagonal } from '../client/src/lib/tilings/rhombitrihexagonal';
import { encodeGeneratorTiles } from '../client/src/lib/tilings/generator-boundary';
import { initializeLeanGeometry } from '../client/src/lib/lean-geometry';
import { useLeanNodeHost } from '../client/src/lib/lean-geometry-node';

const root = process.env.TESSELLA_ROOT ?? process.cwd();
const exe = path.join(root, 'proofs', '.lake', 'build', 'bin', 'bench_native');
const iterationsArg = process.argv.indexOf('--iterations');
const ITERATIONS = iterationsArg > 0 ? Number(process.argv[iterationsArg + 1]) : 30;
const TS_WARMUPS = 5;
const VIR_ITERATIONS = Math.min(ITERATIONS, 5);

if (!existsSync(exe)) {
  throw new Error(`Missing ${exe}; run: cd proofs && lake build bench_native`);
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

function time(run: () => unknown): number {
  for (let i = 0; i < TS_WARMUPS; i++) run();
  const samples: number[] = [];
  for (let i = 0; i < ITERATIONS; i++) {
    const start = performance.now();
    run();
    samples.push(performance.now() - start);
  }
  return median(samples);
}

// The interpreter is far slower, so it gets fewer samples and one warm-up.
function timeVir(run: () => unknown): number {
  run();
  const samples: number[] = [];
  for (let i = 0; i < VIR_ITERATIONS; i++) {
    const start = performance.now();
    run();
    samples.push(performance.now() - start);
  }
  return median(samples);
}

useLeanNodeHost();
const vir = await initializeLeanGeometry();

function rotate(x: number, y: number, angle: number) {
  const c = Math.cos(angle);
  const s = Math.sin(angle);
  return { x: x * c - y * s, y: x * s + y * c };
}

// Same unit-space pruning box the Lean backend adapter uses.
function unitBox(padded: Bounds, rotation: number, radius: number) {
  const corners = [
    rotate(padded.minX, padded.minY, -rotation),
    rotate(padded.maxX, padded.minY, -rotation),
    rotate(padded.maxX, padded.maxY, -rotation),
    rotate(padded.minX, padded.maxY, -rotation),
  ];
  return {
    minX: Math.min(...corners.map((p) => p.x)) / radius,
    minY: Math.min(...corners.map((p) => p.y)) / radius,
    maxX: Math.max(...corners.map((p) => p.x)) / radius,
    maxY: Math.max(...corners.map((p) => p.y)) / radius,
  };
}

function runNative(args: string[]): Record<string, number | string> {
  return JSON.parse(execFileSync(exe, args, { encoding: 'utf8' }));
}

interface Row {
  name: string;
  tsHalves?: number;
  leanHalves?: number;
  tiles: number;
  leanTiles: number;
  tsMs: number;
  leanMs: number;
  virMs: number;
  phases?: Record<string, number>;
}
const rows: Row[] = [];

const TILE_SIZE = 40;
const DETAIL = 4;
for (const [width, height] of [
  [400, 300], [800, 600], [1600, 1200], [2400, 1800], [3200, 2400],
] as const) {
  const bounds = centered(width, height);
  const params = { penroseType: 'P2' as const, iterations: DETAIL };
  const plan = planPenroseSubdivision(bounds, TILE_SIZE, params, 'P2');
  const box = unitBox(plan.paddedBounds, plan.rotation, plan.radius);
  const request = {
    tiling: 'penrose-p2' as const,
    bounds,
    tileSize: TILE_SIZE,
    detail: DETAIL,
  };
  const tsHalves = generatePenroseHalves(bounds, TILE_SIZE, params, 'P2').tris.length;
  const tiles = generatePenrose(bounds, TILE_SIZE, params).length;
  const tsMs = time(() =>
    encodeGeneratorTiles(request, generatePenrose(bounds, TILE_SIZE, params)));
  const lean = runNative([
    'p2', String(ITERATIONS), bits(plan.radius), bits(plan.rotation),
    String(plan.steps), bits(box.minX), bits(box.minY), bits(box.maxX), bits(box.maxY),
  ]);
  // The VIR export rejects depths above 7 (it returns an empty buffer).
  const virMs = plan.steps > 7 ? Number.NaN : timeVir(() => vir.call(
    'TessellaWasm.Generator.penroseP2Pruned', plan.radius, plan.rotation, plan.steps,
    box.minX, box.minY, box.maxX, box.maxY,
  ));
  rows.push({
    name: `p2 ${width}x${height} (steps ${plan.steps})`,
    tsHalves,
    leanHalves: Number(lean.halves),
    tiles,
    leanTiles: Number(lean.tiles),
    tsMs,
    leanMs: Number(lean.totalMs),
    virMs,
    phases: {
      subdivide: Number(lean.subdivideMs),
      merge: Number(lean.mergeMs),
      floats: Number(lean.floatsMs),
    },
  });
}

for (const [width, height] of [[800, 600], [1920, 1080], [3840, 2160]] as const) {
  const bounds = centered(width, height);
  const request = { tiling: 'rhombitrihexagonal' as const, bounds, tileSize: 30 };
  const tiles = generateRhombitrihexagonal(bounds, 30).length;
  const tsMs = time(() =>
    encodeGeneratorTiles(request, generateRhombitrihexagonal(bounds, 30)));
  const lean = runNative([
    'rhombi', String(ITERATIONS), bits(bounds.minX), bits(bounds.minY),
    bits(bounds.maxX), bits(bounds.maxY), bits(30),
  ]);
  const virMs = timeVir(() => vir.call(
    'TessellaWasm.Generator.rhombitrihexagonal',
    bounds.minX, bounds.minY, bounds.maxX, bounds.maxY, 30,
  ));
  rows.push({
    name: `3.4.6.4 ${width}x${height}`,
    tiles,
    leanTiles: Number(lean.tiles),
    tsMs,
    leanMs: Number(lean.totalMs),
    virMs,
  });
}

const f = (value: number) => value.toFixed(value < 10 ? 3 : 1);
console.log(`iterations=${ITERATIONS} (VIR ${VIR_ITERATIONS}) warmups(ts)=${TS_WARMUPS} node=${process.version}`);
console.log('Timings are medians. TypeScript = generate + flatten to Float64Array;');
console.log('native Lean and VIR = subdivide + merge + float conversion (no final viewport filter).\n');
console.log(
  'case'.padEnd(34) + 'halves ts/lean'.padEnd(16) + 'tiles ts/lean'.padEnd(16) +
  'ts ms'.padStart(9) + 'native ms'.padStart(11) + 'native/ts'.padStart(11) +
  'vir ms'.padStart(10) + 'vir/native'.padStart(12),
);
for (const row of rows) {
  const halves = row.tsHalves === undefined ? '' : `${row.tsHalves}/${row.leanHalves}`;
  console.log(
    row.name.padEnd(34) + halves.padEnd(16) + `${row.tiles}/${row.leanTiles}`.padEnd(16) +
    f(row.tsMs).padStart(9) + f(row.leanMs).padStart(11) +
    `${(row.leanMs / row.tsMs).toFixed(1)}x`.padStart(11) +
    (Number.isNaN(row.virMs) ? 'n/a' : f(row.virMs)).padStart(10) +
    (Number.isNaN(row.virMs) ? '' : `${(row.virMs / row.leanMs).toFixed(0)}x`).padStart(12),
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
writeFileSync(file, JSON.stringify({ iterations: ITERATIONS, node: process.version, rows }, null, 2));
console.log(`\nSaved ${path.relative(root, file)}`);
