import { expect, it } from 'vitest';
import { decodeCell600Data } from '../cell600-data';
import { cell600ExactSliceSigns, cell600SnapDirections } from '../cell600-snap-directions';
import { createFourDCameraController } from '@/gpu/rotation-4d';
import { createSimplicialSlicer } from '@/gpu/slice-4d';
import { initializeNativeCore } from '@/lean/core';
import { useNativeNodeHost } from '@/lean/node';
import { nativeCoreBuilt } from '@/lean/__tests__/require-native-core';

const nativeBuilt = nativeCoreBuilt();
useNativeNodeHost();

it.skipIf(!nativeBuilt)('exports exact vertices and complete 600-cell topology', async () => {
  const core = await initializeNativeCore();
  const payload = core.cell600();
  const data = decodeCell600Data(payload);
  expect(data.vertices4D).toHaveLength(120 * 4);
  expect(data.edges).toHaveLength(720 * 2);
  expect(data.triangles).toHaveLength(1200 * 3);
  expect(data.tetrahedra).toHaveLength(600 * 4);
  expect(data.vertices4DZPhi).toHaveLength(120 * 4 * 2);

  for (let vertex = 0; vertex < 120; vertex++) {
    const offset = vertex * 4;
    const norm = data.vertices4D[offset] ** 2 + data.vertices4D[offset + 1] ** 2 +
      data.vertices4D[offset + 2] ** 2 + data.vertices4D[offset + 3] ** 2;
    expect(norm).toBeCloseTo(1, 14);
  }

  const degrees = new Uint8Array(120);
  for (let edge = 0; edge < data.edges.length; edge += 2) {
    degrees[data.edges[edge]]++;
    degrees[data.edges[edge + 1]]++;
  }
  expect(new Set(degrees)).toEqual(new Set([12]));

  const cellsAtVertex = new Uint8Array(120);
  const cellsAtEdge = new Uint8Array(120 * 120);
  const cellsAtFace = new Uint8Array(120 * 120 * 120);
  for (let cell = 0; cell < data.tetrahedra.length; cell += 4) {
    const tetrahedron = Array.from(data.tetrahedra.subarray(cell, cell + 4));
    for (const vertex of tetrahedron) cellsAtVertex[vertex]++;
    for (let left = 0; left < 4; left++) {
      for (let right = left + 1; right < 4; right++) {
        cellsAtEdge[tetrahedron[left] * 120 + tetrahedron[right]]++;
      }
    }
    for (let omitted = 0; omitted < 4; omitted++) {
      const face = tetrahedron.filter((_, index) => index !== omitted);
      cellsAtFace[(face[0] * 120 + face[1]) * 120 + face[2]]++;
    }
  }
  expect(new Set(cellsAtVertex)).toEqual(new Set([20]));
  expect(new Set(Array.from(cellsAtEdge).filter(Boolean))).toEqual(new Set([5]));
  expect(new Set(Array.from(cellsAtFace).filter(Boolean))).toEqual(new Set([2]));

  const firstCopy = payload.slice();
  expect(core.cell600()).toEqual(firstCopy);
  expect(payload).toEqual(firstCopy);
});

it.skipIf(!nativeBuilt)('has exact Euler-valid sections at vertex, edge, face, and cell snaps', async () => {
  const data = decodeCell600Data((await initializeNativeCore()).cell600());
  const directions = cell600SnapDirections(data);
  const camera = createFourDCameraController(directions);
  const slice = createSimplicialSlicer(data);
  for (const direction of directions) {
    camera.selectSnap(direction.id);
    const section = slice(
      camera.snapshot().rotation,
      0,
      cell600ExactSliceSigns(data, direction),
    );
    expect(section.counts.vertices).toBeGreaterThan(3);
    expect(section.counts.edges).toBeGreaterThan(0);
    expect(section.counts.faces).toBeGreaterThan(0);
    expect(section.counts.euler, `${direction.id}: ${JSON.stringify(section.counts)}`).toBe(2);
  }
});

it('rejects malformed 600-cell payloads before narrowing', () => {
  const malformedHeader = new Float64Array(5);
  expect(() => decodeCell600Data(malformedHeader)).toThrow(/header or length/);
});

it.skipIf(!nativeBuilt)('rejects corrupt coefficient and topology entries', async () => {
  const payload = (await initializeNativeCore()).cell600();
  const corrupt = (index: number, value: number) => {
    const copy = payload.slice();
    copy[index] = value;
    return () => decodeCell600Data(copy);
  };
  expect(corrupt(5, 0.5)).toThrow(/vertex coefficients/);
  expect(corrupt(5 + 120 * 8, 120)).toThrow(/edge endpoints/);

  const edgeStart = 5 + 120 * 8;
  const duplicateEdge = payload.slice();
  duplicateEdge.set(duplicateEdge.subarray(edgeStart, edgeStart + 2), edgeStart + 2);
  expect(() => decodeCell600Data(duplicateEdge)).toThrow(/edge/);

  const triangleStart = edgeStart + 720 * 2;
  const duplicateTriangle = payload.slice();
  duplicateTriangle.set(duplicateTriangle.subarray(triangleStart, triangleStart + 3), triangleStart + 3);
  expect(() => decodeCell600Data(duplicateTriangle)).toThrow(/triangle/);

  const tetrahedronStart = triangleStart + 1200 * 3;
  const duplicateTetrahedron = payload.slice();
  duplicateTetrahedron.set(
    duplicateTetrahedron.subarray(tetrahedronStart, tetrahedronStart + 4),
    tetrahedronStart + 4,
  );
  expect(() => decodeCell600Data(duplicateTetrahedron)).toThrow(/tetrahedron/);
});
