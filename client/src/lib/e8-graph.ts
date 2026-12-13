/** Exact doubled coordinates and unordered edges exported by the Lean core. */
export interface E8Graph {
  roots: Float32Array;
  edges: Uint16Array;
  orbit: Uint16Array;
}

const ROOTS = 240;
const EDGES = 6720;
const ORBIT = 30;
const COORDINATES = 8;
const PAYLOAD_LENGTH = 3 + ROOTS * COORDINATES + EDGES * 2 + ORBIT;

/** Validate before narrowing the versioned native buffer to GPU types. */
export function decodeE8Graph(payload: Float64Array): E8Graph {
  if (payload.length !== PAYLOAD_LENGTH || payload[0] !== 1 ||
      payload[1] !== ROOTS || payload[2] !== EDGES) {
    throw new Error('Malformed E8 graph header or length.');
  }
  const coordinates = payload.subarray(3, 3 + ROOTS * COORDINATES);
  const seenRoots = new Set<string>();
  for (let i = 0; i < ROOTS; i++) {
    const root = coordinates.subarray(i * COORDINATES, (i + 1) * COORDINATES);
    if (root.some(x => !Number.isInteger(x) || Math.abs(x) > 2) ||
        root.reduce((sum, x) => sum + x * x, 0) !== 8 ||
        root.reduce((sum, x) => sum + x, 0) % 4 !== 0 ||
        root.some(x => Math.abs(x % 2) !== Math.abs(root[0] % 2))) {
      throw new Error('Malformed E8 root coordinates.');
    }
    const key = root.join(',');
    if (seenRoots.has(key)) throw new Error('Duplicate E8 root.');
    seenRoots.add(key);
  }
  const edgeStart = 3 + ROOTS * COORDINATES;
  const edgeValues = payload.subarray(edgeStart, edgeStart + EDGES * 2);
  const seenEdges = new Set<number>();
  for (let i = 0; i < edgeValues.length; i += 2) {
    const a = edgeValues[i];
    const b = edgeValues[i + 1];
    if (!Number.isInteger(a) || !Number.isInteger(b) || a < 0 || a >= b || b >= ROOTS) {
      throw new Error('Malformed E8 edge endpoints.');
    }
    let dot = 0;
    for (let k = 0; k < COORDINATES; k++) {
      dot += coordinates[a * COORDINATES + k] * coordinates[b * COORDINATES + k];
    }
    const key = a * ROOTS + b;
    if (dot !== 4 || seenEdges.has(key)) throw new Error('Invalid or duplicate E8 edge.');
    seenEdges.add(key);
  }
  const orbitValues = payload.subarray(edgeStart + EDGES * 2);
  if (orbitValues.some(index => !Number.isInteger(index) || index < 0 || index >= ROOTS) ||
      new Set(orbitValues).size !== ORBIT) {
    throw new Error('Malformed E8 Coxeter orbit.');
  }
  return {
    roots: Float32Array.from(coordinates),
    edges: Uint16Array.from(edgeValues),
    orbit: Uint16Array.from(orbitValues),
  };
}

/** First Fourier mode of the 30-step simple-reflection orbit, in doubled space. */
export function e8CoxeterFrame(graph: E8Graph): readonly [Float64Array, Float64Array] {
  const x = new Float64Array(COORDINATES);
  const y = new Float64Array(COORDINATES);
  for (let step = 0; step < ORBIT; step++) {
    const angle = 2 * Math.PI * step / ORBIT;
    const index = graph.orbit[step] * COORDINATES;
    for (let k = 0; k < COORDINATES; k++) {
      x[k] += Math.cos(angle) * graph.roots[index + k];
      y[k] += Math.sin(angle) * graph.roots[index + k];
    }
  }
  for (const axis of [x, y]) {
    const norm = Math.hypot(...Array.from(axis));
    if (!Number.isFinite(norm) || norm < 1e-12) {
      throw new Error('Degenerate E8 Coxeter plane.');
    }
    for (let k = 0; k < COORDINATES; k++) axis[k] /= norm;
  }
  const dot = x.reduce((sum, value, k) => sum + value * y[k], 0);
  if (Math.abs(dot) > 1e-12) throw new Error('Invalid E8 Coxeter plane.');
  return [x, y];
}
