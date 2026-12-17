import { describe, expect, it } from 'vitest';
import { createSimplicialSlicer } from './slice-4d';

const simplex4D = {
  vertices4D: new Float64Array([
    0, 0, 0, 0,
    1, 0, 0, 0,
    0, 1, 0, 0,
    0, 0, 1, 0,
    0, 0, 0, 1,
  ]),
  edges: new Uint16Array([
    0, 1, 0, 2, 0, 3, 0, 4,
    1, 2, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4,
  ]),
  triangles: new Uint16Array([
    0, 1, 2, 0, 1, 3, 0, 1, 4, 0, 2, 3, 0, 2, 4,
    0, 3, 4, 1, 2, 3, 1, 2, 4, 1, 3, 4, 2, 3, 4,
  ]),
  tetrahedra: new Uint16Array([
    0, 1, 2, 3, 0, 1, 2, 4, 0, 1, 3, 4, 0, 2, 3, 4, 1, 2, 3, 4,
  ]),
};
const identity = new Float64Array([
  1, 0, 0, 0,
  0, 1, 0, 0,
  0, 0, 1, 0,
  0, 0, 0, 1,
]);

describe('4D simplicial slicing', () => {
  it('builds a closed tetrahedral section and its shaded and edge buffers', () => {
    const slice = createSimplicialSlicer(simplex4D)(identity, 0.2);
    expect(slice.counts).toEqual({ vertices: 4, edges: 6, faces: 4, euler: 2 });
    expect(slice.triangles).toHaveLength(12);
    expect(slice.surfaceVertices).toHaveLength(12 * 6);
    expect(slice.edgePositions).toHaveLength(6 * 6);
    expect(Array.from(slice.vertices).every(Number.isFinite)).toBe(true);
  });

  it('uses supplied exact side classifications at degenerate slice vertices', () => {
    const slice = createSimplicialSlicer(simplex4D)(
      identity, 0.2, new Int8Array([-1, -1, -1, -1, 1]),
    );
    expect(slice.counts).toEqual({ vertices: 4, edges: 6, faces: 4, euler: 2 });
  });

  it('rejects malformed or incomplete simplicial boundaries and rotations', () => {
    const missingFace = { ...simplex4D, triangles: simplex4D.triangles.slice(3) };
    expect(() => createSimplicialSlicer(missingFace)).toThrow(/missing simplex/);
    const slice = createSimplicialSlicer(simplex4D);
    expect(() => slice(new Float64Array(15))).toThrow(/rotation/);
  });
});
