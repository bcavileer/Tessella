/** Exact 600-cell data decoded from the Lean native core. */
export interface Cell600Data {
  /** Unit 4D coordinates after evaluating the exact doubled ZPhi coefficients. */
  vertices4D: Float64Array;
  /** Exact (a, b) coefficients for each coordinate a + bφ, before division by two. */
  vertices4DZPhi: Float64Array;
  edges: Uint16Array;
  triangles: Uint16Array;
  tetrahedra: Uint16Array;
}

const VERTEX_COUNT = 120;
const EDGE_COUNT = 720;
const TRIANGLE_COUNT = 1200;
const TETRAHEDRON_COUNT = 600;
const HEADER_LENGTH = 5;
const VERTEX_COEFFICIENTS = VERTEX_COUNT * 4 * 2;
const EDGE_START = HEADER_LENGTH + VERTEX_COEFFICIENTS;
const TRIANGLE_START = EDGE_START + EDGE_COUNT * 2;
const TETRAHEDRON_START = TRIANGLE_START + TRIANGLE_COUNT * 3;
const PAYLOAD_LENGTH = TETRAHEDRON_START + TETRAHEDRON_COUNT * 4;
const GOLDEN_RATIO = (1 + Math.sqrt(5)) / 2;

type ZPhi = readonly [bigint, bigint];

function addZPhi(left: ZPhi, right: ZPhi): ZPhi {
  return [left[0] + right[0], left[1] + right[1]];
}

function multiplyZPhi(left: ZPhi, right: ZPhi): ZPhi {
  const [a, b] = left;
  const [c, d] = right;
  return [a * c + b * d, a * d + b * c + b * d];
}

function dotVertices(
  coefficients: readonly (readonly ZPhi[])[],
  left: number,
  right: number,
): ZPhi {
  let dot: ZPhi = [BigInt(0), BigInt(0)];
  for (let coordinate = 0; coordinate < 4; coordinate++) {
    dot = addZPhi(
      dot,
      multiplyZPhi(coefficients[left][coordinate], coefficients[right][coordinate]),
    );
  }
  return dot;
}

function requireIndex(value: number, maximum: number, label: string): number {
  if (!Number.isInteger(value) || value < 0 || value >= maximum) {
    throw new Error(`Malformed 600-cell ${label}.`);
  }
  return value;
}

function requireSortedSimplex(
  values: readonly number[],
  maximum: number,
  label: string,
): void {
  let previous = -1;
  for (const value of values) {
    const index = requireIndex(value, maximum, label);
    if (index <= previous) throw new Error(`Malformed 600-cell ${label}.`);
    previous = index;
  }
}

function hasExpectedDot(
  coefficients: readonly (readonly ZPhi[])[],
  left: number,
  right: number,
): boolean {
  const [a, b] = dotVertices(coefficients, left, right);
  return a === BigInt(0) && b === BigInt(2);
}

function edgeKey(left: number, right: number): number {
  return left * VERTEX_COUNT + right;
}

/** Validate the exact coefficient/index ABI before converting it for rendering. */
export function decodeCell600Data(payload: Float64Array): Cell600Data {
  if (payload.length !== PAYLOAD_LENGTH ||
      payload[0] !== 1 ||
      payload[1] !== VERTEX_COUNT ||
      payload[2] !== EDGE_COUNT ||
      payload[3] !== TRIANGLE_COUNT ||
      payload[4] !== TETRAHEDRON_COUNT) {
    throw new Error('Malformed 600-cell payload header or length.');
  }

  const coefficients: ZPhi[][] = [];
  const vertices4D = new Float64Array(VERTEX_COUNT * 4);
  const vertices4DZPhi = new Float64Array(VERTEX_COEFFICIENTS);
  const seenVertices = new Set<string>();
  for (let vertex = 0; vertex < VERTEX_COUNT; vertex++) {
    const vertexCoefficients: ZPhi[] = [];
    for (let coordinate = 0; coordinate < 4; coordinate++) {
      const offset = HEADER_LENGTH + vertex * 8 + coordinate * 2;
      const a = payload[offset];
      const b = payload[offset + 1];
      if (!Number.isSafeInteger(a) || !Number.isSafeInteger(b)) {
        throw new Error('Malformed 600-cell vertex coefficients.');
      }
      const pair: ZPhi = [BigInt(a), BigInt(b)];
      vertexCoefficients.push(pair);
      vertices4DZPhi[vertex * 8 + coordinate * 2] = a;
      vertices4DZPhi[vertex * 8 + coordinate * 2 + 1] = b;
      vertices4D[vertex * 4 + coordinate] = (a + b * GOLDEN_RATIO) / 2;
    }
    const key = vertexCoefficients.flatMap(([a, b]) => [a.toString(), b.toString()]).join(',');
    if (seenVertices.has(key)) throw new Error('Duplicate 600-cell vertex.');
    seenVertices.add(key);
    coefficients.push(vertexCoefficients);
    const [normA, normB] = dotVertices(coefficients, vertex, vertex);
    if (normA !== BigInt(4) || normB !== BigInt(0)) {
      throw new Error('Malformed 600-cell vertex norm.');
    }
  }

  const edgePairs = new Set<number>();
  for (let offset = EDGE_START; offset < TRIANGLE_START; offset += 2) {
    const left = requireIndex(payload[offset], VERTEX_COUNT, 'edge endpoints');
    const right = requireIndex(payload[offset + 1], VERTEX_COUNT, 'edge endpoints');
    requireSortedSimplex([left, right], VERTEX_COUNT, 'edge endpoints');
    const key = edgeKey(left, right);
    if (edgePairs.has(key) || !hasExpectedDot(coefficients, left, right)) {
      throw new Error('Invalid or duplicate 600-cell edge.');
    }
    edgePairs.add(key);
  }

  const triangleKeys = new Set<string>();
  const trianglesAtEdge = new Map<number, number>();
  for (let offset = TRIANGLE_START; offset < TETRAHEDRON_START; offset += 3) {
    const triangle = [
      requireIndex(payload[offset], VERTEX_COUNT, 'triangle vertices'),
      requireIndex(payload[offset + 1], VERTEX_COUNT, 'triangle vertices'),
      requireIndex(payload[offset + 2], VERTEX_COUNT, 'triangle vertices'),
    ];
    requireSortedSimplex(triangle, VERTEX_COUNT, 'triangle vertices');
    const key = triangle.join(',');
    const edges = [
      edgeKey(triangle[0], triangle[1]),
      edgeKey(triangle[0], triangle[2]),
      edgeKey(triangle[1], triangle[2]),
    ];
    if (triangleKeys.has(key) ||
        !hasExpectedDot(coefficients, triangle[0], triangle[1]) ||
        !hasExpectedDot(coefficients, triangle[0], triangle[2]) ||
        !hasExpectedDot(coefficients, triangle[1], triangle[2]) ||
        edges.some(edge => !edgePairs.has(edge))) {
      throw new Error('Invalid or duplicate 600-cell triangle.');
    }
    for (const edge of edges) trianglesAtEdge.set(edge, (trianglesAtEdge.get(edge) ?? 0) + 1);
    triangleKeys.add(key);
  }
  if (Array.from(edgePairs).some(edge => trianglesAtEdge.get(edge) !== 5)) {
    throw new Error('Invalid 600-cell edge-face incidence.');
  }

  const tetrahedronKeys = new Set<string>();
  const tetrahedraAtTriangle = new Map<string, number>();
  for (let offset = TETRAHEDRON_START; offset < PAYLOAD_LENGTH; offset += 4) {
    const tetrahedron = [
      requireIndex(payload[offset], VERTEX_COUNT, 'tetrahedron vertices'),
      requireIndex(payload[offset + 1], VERTEX_COUNT, 'tetrahedron vertices'),
      requireIndex(payload[offset + 2], VERTEX_COUNT, 'tetrahedron vertices'),
      requireIndex(payload[offset + 3], VERTEX_COUNT, 'tetrahedron vertices'),
    ];
    requireSortedSimplex(tetrahedron, VERTEX_COUNT, 'tetrahedron vertices');
    const key = tetrahedron.join(',');
    if (tetrahedronKeys.has(key)) throw new Error('Duplicate 600-cell tetrahedron.');
    const faces: string[] = [];
    for (let omitted = 0; omitted < 4; omitted++) {
      const face = tetrahedron.filter((_, index) => index !== omitted);
      const faceKey = face.join(',');
      if (!triangleKeys.has(faceKey)) throw new Error('Invalid 600-cell tetrahedron face.');
      faces.push(faceKey);
    }
    for (let left = 0; left < 4; left++) {
      for (let right = left + 1; right < 4; right++) {
        if (!hasExpectedDot(coefficients, tetrahedron[left], tetrahedron[right])) {
          throw new Error('Invalid 600-cell tetrahedron.');
        }
      }
    }
    for (const face of faces) {
      tetrahedraAtTriangle.set(face, (tetrahedraAtTriangle.get(face) ?? 0) + 1);
    }
    tetrahedronKeys.add(key);
  }
  if (Array.from(triangleKeys).some(face => tetrahedraAtTriangle.get(face) !== 2)) {
    throw new Error('Invalid 600-cell face-cell incidence.');
  }

  return {
    vertices4D,
    vertices4DZPhi,
    edges: Uint16Array.from(payload.subarray(EDGE_START, TRIANGLE_START)),
    triangles: Uint16Array.from(payload.subarray(TRIANGLE_START, TETRAHEDRON_START)),
    tetrahedra: Uint16Array.from(payload.subarray(TETRAHEDRON_START)),
  };
}
