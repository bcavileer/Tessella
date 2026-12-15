import { expect, it } from 'vitest';
import { decodeE8Graph, e8CoxeterFrame } from '@/lib/e8/e8-graph';
import { initializeNativeCore } from '@/lib/native/lean-native';
import { useNativeNodeHost } from '@/lib/native/lean-native-node';
import { nativeCoreBuilt } from '@/lib/native/__tests__/require-native-core';

const nativeBuilt = nativeCoreBuilt();
useNativeNodeHost();

it.skipIf(!nativeBuilt)('exports the complete E8 graph and the oriented Coxeter plane', async () => {
  const core = await initializeNativeCore();
  const first = core.e8Graph();
  const graph = decodeE8Graph(first);
  expect(graph.roots).toHaveLength(240 * 8);
  expect(graph.edges).toHaveLength(6720 * 2);
  expect(graph.orbit).toHaveLength(30);
  const degrees = new Uint16Array(240);
  for (let i = 0; i < graph.edges.length; i += 2) {
    degrees[graph.edges[i]]++;
    degrees[graph.edges[i + 1]]++;
  }
  expect(new Set(degrees)).toEqual(new Set([56]));

  const [xAxis, yAxis] = e8CoxeterFrame(graph);
  const project = (root: number[], axis: Float64Array) =>
    root.reduce((sum, value, i) => sum + value * axis[i] / 2, 0);
  const angle = 2 * Math.PI / 30;
  const cosine = Math.cos(angle);
  const sine = Math.sin(angle);
  for (let i = 0; i < graph.orbit.length; i++) {
    const rootIndex = graph.orbit[i];
    const nextIndex = graph.orbit[(i + 1) % graph.orbit.length];
    const root = graph.roots.subarray(rootIndex * 8, rootIndex * 8 + 8);
    const next = graph.roots.subarray(nextIndex * 8, nextIndex * 8 + 8);
    const x = project(Array.from(root), xAxis);
    const y = project(Array.from(root), yAxis);
    expect(Math.abs(project(Array.from(next), xAxis) - (cosine * x - sine * y))).toBeLessThan(1e-12);
    expect(Math.abs(project(Array.from(next), yAxis) - (sine * x + cosine * y))).toBeLessThan(1e-12);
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
