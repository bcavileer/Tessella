import { expect, it } from 'vitest';
import { initializeLeanGeometry } from '@/lib/lean-geometry';
import { decodeGeneratorBuffer } from '../generator-boundary';
import { useLeanNodeHost } from '@/lib/lean-geometry-node';
import { Point } from '@/types/tiling';
import { initialWheel, mergeHalves, subdivideP2 } from '../penrose';

const PHI = (1 + Math.sqrt(5)) / 2;

function vertexError(actual: Point[], expected: Point[]): number {
  const unused = [...expected];
  let maximum = 0;
  for (const point of actual) {
    let bestIndex = 0;
    let best = Number.POSITIVE_INFINITY;
    for (let index = 0; index < unused.length; index++) {
      const distance = Math.hypot(
        point.x - unused[index].x,
        point.y - unused[index].y,
      );
      if (distance < best) {
        best = distance;
        bestIndex = index;
      }
    }
    maximum = Math.max(maximum, best);
    unused.splice(bestIndex, 1);
  }
  return maximum;
}

it('matches the TypeScript P2 patch through the exact Lean VIR generator', async () => {
  useLeanNodeHost();
  const program = await initializeLeanGeometry();
  const depth = 2;
  const values = program.call('TessellaWasm.Generator.penroseP2', 1000, depth);
  if (!Array.isArray(values)) throw new Error('invalid Lean buffer');
  const actual = decodeGeneratorBuffer(values, {
    tiling: 'penrose-p2',
    bounds: { minX: 0, minY: 0, maxX: 0, maxY: 0 },
    tileSize: 1,
    detail: depth,
  });

  let halves = initialWheel(1000, 'P2');
  for (let level = 0; level < depth; level++) {
    halves = subdivideP2(halves);
  }
  const expected = mergeHalves(halves, 1000 / PHI ** depth / 100);

  expect(actual).toHaveLength(expected.length);
  const unmatched = [...expected];
  let maximumError = 0;
  for (const tile of actual) {
    let bestIndex = 0;
    let best = Number.POSITIVE_INFINITY;
    for (let index = 0; index < unmatched.length; index++) {
      if (tile.vertices.length !== unmatched[index].vertices.length) continue;
      const error = vertexError(tile.vertices, unmatched[index].vertices);
      if (error < best) {
        best = error;
        bestIndex = index;
      }
    }
    maximumError = Math.max(maximumError, best);
    unmatched.splice(bestIndex, 1);
  }

  expect(maximumError).toBeLessThan(1e-9);
  expect(unmatched).toHaveLength(0);
});
