import { existsSync } from 'node:fs';
import path from 'node:path';
import { expect, it } from 'vitest';
import { decodeE8Graph, e8CoxeterFrame } from '@/lib/e8/e8-graph';
import { initializeNativeCore } from '@/lib/native/lean-native';
import { useNativeNodeHost } from '@/lib/native/lean-native-node';

const wasmPath = path.join(process.cwd(), 'generated/lean-native/tessella-core.wasm');
const nativeBuilt = existsSync(wasmPath);
if (!nativeBuilt && process.env.TESSELLA_REQUIRE_NATIVE === '1') {
  throw new Error('The Lean Wasm core is missing; run npm run build:wasm.');
}
useNativeNodeHost();

function referenceRoots(): number[][] {
  const roots: number[][] = [];
  for (let i = 0; i < 8; i++) {
    for (let j = i + 1; j < 8; j++) {
      for (const a of [-2, 2]) for (const b of [-2, 2]) {
        const root = Array<number>(8).fill(0);
        root[i] = a;
        root[j] = b;
        roots.push(root);
      }
    }
  }
  for (let mask = 0; mask < 256; mask++) {
    const root = Array.from({ length: 8 }, (_, i) => mask & (1 << i) ? 1 : -1);
    if (root.reduce((a, b) => a + b, 0) % 4 === 0) roots.push(root);
  }
  return roots;
}

function reflect(root: number[], simple: number[]): number[] {
  const factor = root.reduce((sum, value, i) => sum + value * simple[i], 0) / 4;
  return root.map((value, i) => value - factor * simple[i]);
}

function coxeter(root: number[]): number[] {
  const simple = [
    [1, -1, -1, -1, -1, -1, -1, 1],
    [2, 2, 0, 0, 0, 0, 0, 0],
    ...Array.from({ length: 6 }, (_, i) =>
      Array.from({ length: 8 }, (_, j) => 2 * (Number(j === i + 1) - Number(j === i)))),
  ];
  return simple.reduce(reflect, root);
}

it.skipIf(!nativeBuilt)('exports the complete E8 graph and the oriented Coxeter plane', async () => {
  const core = await initializeNativeCore();
  const first = core.e8Graph();
  const graph = decodeE8Graph(first);
  const actualRoots = Array.from({ length: 240 }, (_, i) =>
    Array.from(graph.roots.subarray(i * 8, i * 8 + 8)));
  expect(new Set(actualRoots.map(root => root.join(','))))
    .toEqual(new Set(referenceRoots().map(root => root.join(','))));

  const expectedEdges = new Set<string>();
  const degree = Array<number>(240).fill(0);
  for (let i = 0; i < 240; i++) for (let j = i + 1; j < 240; j++) {
    const distance = actualRoots[i].reduce((sum, value, k) =>
      sum + (value - actualRoots[j][k]) ** 2, 0);
    expect(distance).toBeGreaterThanOrEqual(8);
    if (distance === 8) {
      expectedEdges.add(`${i},${j}`);
      degree[i]++;
      degree[j]++;
    }
  }
  const actualEdges = new Set<string>();
  for (let i = 0; i < graph.edges.length; i += 2) {
    actualEdges.add(`${graph.edges[i]},${graph.edges[i + 1]}`);
  }
  expect(expectedEdges.size).toBe(6720);
  expect(actualEdges).toEqual(expectedEdges);
  expect(new Set(degree)).toEqual(new Set([56]));

  const [xAxis, yAxis] = e8CoxeterFrame(graph);
  const project = (root: number[], axis: Float64Array) =>
    root.reduce((sum, value, i) => sum + value * axis[i] / 2, 0);
  const angle = 2 * Math.PI / 30;
  const cosine = Math.cos(angle);
  const sine = Math.sin(angle);
  for (const root of actualRoots) {
    const rotated = coxeter(root);
    const x = project(root, xAxis);
    const y = project(root, yAxis);
    expect(Math.abs(project(rotated, xAxis) - (cosine * x - sine * y))).toBeLessThan(1e-12);
    expect(Math.abs(project(rotated, yAxis) - (sine * x + cosine * y))).toBeLessThan(1e-12);
  }
  for (let i = 0; i < graph.orbit.length; i++) {
    const root = actualRoots[graph.orbit[i]];
    expect(coxeter(root)).toEqual(actualRoots[graph.orbit[(i + 1) % graph.orbit.length]]);
  }
  const copy = first.slice();
  expect(core.e8Graph()).toEqual(copy);
  expect(first).toEqual(copy);
}, 120_000);

it('rejects malformed E8 graph buffers', () => {
  expect(() => decodeE8Graph(new Float64Array([1, 240, 6720]))).toThrow(/header or length/);
});

it.skipIf(!nativeBuilt)('rejects corrupt roots, edges, and orbit indices before narrowing', async () => {
  const payload = (await initializeNativeCore()).e8Graph();
  const corrupt = (index: number, value: number) => {
    const copy = payload.slice();
    copy[index] = value;
    return () => decodeE8Graph(copy);
  };
  expect(corrupt(3, 0.5)).toThrow(/root coordinates/);
  expect(corrupt(3 + 240 * 8, 240)).toThrow(/edge endpoints/);
  expect(corrupt(3 + 240 * 8 + 6720 * 2, 240)).toThrow(/orbit/);
  const duplicate = payload.slice();
  duplicate.set(duplicate.subarray(3, 11), 11);
  expect(() => decodeE8Graph(duplicate)).toThrow(/Duplicate E8 root/);
});
