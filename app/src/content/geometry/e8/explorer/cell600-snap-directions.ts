import type { SnapDirection4 } from '@/gpu/rotation-4d';
import type { Cell600Data } from './cell600-data';

export interface Cell600SnapDirection extends SnapDirection4 {
  exactCoefficients: Float64Array;
}

const SIMPLEXES = {
  vertex: { label: 'Vertex direction', indices: (data: Cell600Data) => [data.edges[0]] },
  edge: { label: 'Edge direction', indices: (data: Cell600Data) => Array.from(data.edges.subarray(0, 2)) },
  face: { label: 'Face direction', indices: (data: Cell600Data) => Array.from(data.triangles.subarray(0, 3)) },
  cell: { label: 'Cell direction', indices: (data: Cell600Data) => Array.from(data.tetrahedra.subarray(0, 4)) },
} as const;

function multiplyZPhi(leftA: bigint, leftB: bigint, rightA: bigint, rightB: bigint): [bigint, bigint] {
  return [
    leftA * rightA + leftB * rightB,
    leftA * rightB + leftB * rightA + leftB * rightB,
  ];
}

function signZPhi(a: bigint, b: bigint): -1 | 0 | 1 {
  const zero = BigInt(0);
  if (a === zero && b === zero) return 0;
  const rational = BigInt(2) * a + b;
  if (b === zero) return rational < zero ? -1 : 1;
  if (rational >= zero && b > zero) return 1;
  if (rational <= zero && b < zero) return -1;
  const rationalSquare = rational * rational;
  const radicalSquare = BigInt(5) * b * b;
  if (b > zero) return radicalSquare > rationalSquare ? 1 : -1;
  return rationalSquare > radicalSquare ? 1 : -1;
}

export function cell600SnapDirections(data: Cell600Data): Cell600SnapDirection[] {
  return Object.entries(SIMPLEXES).map(([id, simplex]) => {
    const indices = simplex.indices(data);
    const exactCoefficients = new Float64Array(8);
    const direction = [0, 0, 0, 0];
    for (const vertex of indices) {
      for (let coordinate = 0; coordinate < 4; coordinate++) {
        const source = vertex * 8 + coordinate * 2;
        const target = coordinate * 2;
        exactCoefficients[target] += data.vertices4DZPhi[source];
        exactCoefficients[target + 1] += data.vertices4DZPhi[source + 1];
        direction[coordinate] += data.vertices4D[vertex * 4 + coordinate];
      }
    }
    const magnitude = Math.hypot(...direction);
    if (!(magnitude > 0)) throw new Error(`600-cell ${id} direction is zero.`);
    return {
      id,
      label: simplex.label,
      direction: direction as [number, number, number, number],
      exactCoefficients,
    };
  });
}

export function cell600ExactSliceSigns(
  data: Cell600Data,
  normal: Cell600SnapDirection,
): Int8Array {
  const signs = new Int8Array(data.vertices4D.length / 4);
  for (let vertex = 0; vertex < signs.length; vertex++) {
    let sumA = BigInt(0);
    let sumB = BigInt(0);
    for (let coordinate = 0; coordinate < 4; coordinate++) {
      const directionIndex = coordinate * 2;
      const vertexIndex = vertex * 8 + directionIndex;
      const [productA, productB] = multiplyZPhi(
        BigInt(normal.exactCoefficients[directionIndex]),
        BigInt(normal.exactCoefficients[directionIndex + 1]),
        BigInt(data.vertices4DZPhi[vertexIndex]),
        BigInt(data.vertices4DZPhi[vertexIndex + 1]),
      );
      sumA += productA;
      sumB += productB;
    }
    signs[vertex] = signZPhi(sumA, sumB);
  }
  return signs;
}
