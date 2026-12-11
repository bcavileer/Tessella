import { Point, Tile, TilingType, PatternParameters } from '@/types/tiling';
import {
  Bounds,
  bbox,
  pointInPolygon,
  signedArea,
} from './geometry';
import { getTiling } from './index';
import {
  ActiveGeneratorBackend,
  REGISTRY_GENERATOR_BACKEND,
} from './generator-boundary';

const MAX_INSPECTION_TILES = 10_000;
const DEFAULT_SAMPLES = 256;
const MAX_SAMPLES = 1_000;

export interface CoverageResult {
  sampled: number;
  gaps: Point[];
  overlaps: Point[];
}

export interface EdgeMatchResult {
  interiorEdges: number;
  mismatched: string[];
}

export interface TilingInspection {
  schemaVersion: 1;
  tiling: {
    id: TilingType;
    name: string;
    notation: string;
    periodic: boolean;
  };
  request: {
    bounds: Bounds;
    tileSize: number;
    parameters: PatternParameters;
    coordinateTolerance: number;
  };
  summary: {
    tileCount: number;
    polygonCounts: Record<string, number>;
    degenerateTileCount: number;
    vertexCount: number;
    interiorVertexCount: number;
    edgeCount: number;
    sharedEdgeCount: number;
    boundaryEdgeCount: number;
    nonManifoldEdgeCount: number;
    unmatchedInteriorEdgeCount: number;
    vertexConfigurations: { configuration: string; count: number }[];
    angleSumFailureCount: number;
  };
  coverage: {
    method: 'deterministic-sampling';
    requestedSamples: number;
    sampled: number;
    gapSampleCount: number;
    overlapSampleCount: number;
    gapExamples: Point[];
    overlapExamples: Point[];
  };
  diagnostics: {
    status: 'no-issues-detected' | 'issues-detected' | 'inconclusive';
    backend: ActiveGeneratorBackend;
    unmatchedInteriorEdges: string[];
    nonManifoldEdges: string[];
    angleSumFailures: { point: Point; angleSum: number }[];
  };
  limitations: string[];
}

/** Reproducible PRNG shared by geometry tests and inspection reports. */
export function mulberry32(seed: number): () => number {
  let a = seed >>> 0;
  return () => {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function quantize(value: number, epsilon: number): number {
  return Math.round(value / epsilon);
}

function pointKey(p: Point, epsilon: number): string {
  return `${quantize(p.x, epsilon)},${quantize(p.y, epsilon)}`;
}

function edgeKey(a: Point, b: Point, epsilon: number): string {
  const ka = pointKey(a, epsilon);
  const kb = pointKey(b, epsilon);
  return ka < kb ? `${ka}|${kb}` : `${kb}|${ka}`;
}

/** Distance from point p to segment a–b. */
function distToSegment(p: Point, a: Point, b: Point): number {
  const dx = b.x - a.x;
  const dy = b.y - a.y;
  const lenSq = dx * dx + dy * dy;
  if (lenSq === 0) return Math.hypot(p.x - a.x, p.y - a.y);
  let t = ((p.x - a.x) * dx + (p.y - a.y) * dy) / lenSq;
  t = Math.max(0, Math.min(1, t));
  return Math.hypot(p.x - (a.x + t * dx), p.y - (a.y + t * dy));
}

function minEdgeDistance(p: Point, tile: Tile): number {
  let min = Infinity;
  const v = tile.vertices;
  for (let i = 0; i < v.length; i++) {
    min = Math.min(min, distToSegment(p, v[i], v[(i + 1) % v.length]));
  }
  return min;
}

/**
 * Sample points in `core` and report locations covered by zero or multiple
 * tiles. This is diagnostic sampling, not a proof of complete coverage.
 */
export function checkCoverage(
  tiles: Tile[],
  core: Bounds,
  samples = 2_000,
  edgeEpsilon = 1e-3,
  seed = 42
): CoverageResult {
  const rand = mulberry32(seed);
  const gaps: Point[] = [];
  const overlaps: Point[] = [];
  const candidates = tiles
    .map((t) => ({ t, box: bbox(t.vertices) }))
    .filter(
      ({ box }) =>
        box.maxX >= core.minX &&
        box.minX <= core.maxX &&
        box.maxY >= core.minY &&
        box.minY <= core.maxY
    );
  let sampled = 0;
  for (let i = 0; i < samples; i++) {
    const p: Point = {
      x: core.minX + rand() * (core.maxX - core.minX),
      y: core.minY + rand() * (core.maxY - core.minY),
    };
    let count = 0;
    let nearEdge = false;
    for (const { t, box } of candidates) {
      if (p.x < box.minX || p.x > box.maxX || p.y < box.minY || p.y > box.maxY)
        continue;
      if (minEdgeDistance(p, t) < edgeEpsilon) {
        nearEdge = true;
        break;
      }
      if (pointInPolygon(p, t.vertices)) count++;
    }
    if (nearEdge) continue;
    sampled++;
    if (count === 0) gaps.push(p);
    if (count > 1) overlaps.push(p);
  }
  return { sampled, gaps, overlaps };
}

/**
 * Check that full tile edges well inside `core` are each shared by exactly
 * two tiles. Partial-edge and T-junction mismatches are reported as unmatched.
 */
export function checkEdgeToEdge(
  tiles: Tile[],
  core: Bounds,
  epsilon = 1e-4
): EdgeMatchResult {
  const counts = new Map<string, number>();
  for (const tile of tiles) {
    const v = tile.vertices;
    for (let i = 0; i < v.length; i++) {
      const key = edgeKey(v[i], v[(i + 1) % v.length], epsilon);
      counts.set(key, (counts.get(key) || 0) + 1);
    }
  }
  let interiorEdges = 0;
  const mismatched: string[] = [];
  for (const tile of tiles) {
    const v = tile.vertices;
    for (let i = 0; i < v.length; i++) {
      const a = v[i];
      const b = v[(i + 1) % v.length];
      const inside =
        a.x > core.minX && a.x < core.maxX && a.y > core.minY && a.y < core.maxY &&
        b.x > core.minX && b.x < core.maxX && b.y > core.minY && b.y < core.maxY;
      if (!inside) continue;
      interiorEdges++;
      const count = counts.get(edgeKey(a, b, epsilon)) || 0;
      if (count !== 2) {
        mismatched.push(
          `edge (${a.x.toFixed(3)},${a.y.toFixed(3)})-(${b.x.toFixed(3)},${b.y.toFixed(3)}) shared by ${count} tiles`
        );
      }
    }
  }
  return { interiorEdges, mismatched };
}

function interiorAngle(vertices: Point[], index: number): number {
  const count = vertices.length;
  const previous = vertices[(index + count - 1) % count];
  const current = vertices[index];
  const next = vertices[(index + 1) % count];
  const ax = previous.x - current.x;
  const ay = previous.y - current.y;
  const bx = next.x - current.x;
  const by = next.y - current.y;
  const cross = ax * by - ay * bx;
  const dot = ax * bx + ay * by;
  const smallerAngle = Math.atan2(Math.abs(cross), dot);
  const orientation = Math.sign(signedArea(vertices));
  return cross * orientation < 0 ? smallerAngle : 2 * Math.PI - smallerAngle;
}

function canonicalCycle(values: string[]): string {
  let smallest = values.join('-');
  for (let i = 1; i < values.length; i++) {
    const rotated = values.slice(i).concat(values.slice(0, i)).join('-');
    if (rotated < smallest) smallest = rotated;
  }
  return smallest;
}

function insetBounds(bounds: Bounds, amount: number): Bounds {
  const maxInsetX = Math.max(0, (bounds.maxX - bounds.minX) / 4);
  const maxInsetY = Math.max(0, (bounds.maxY - bounds.minY) / 4);
  const insetX = Math.min(amount, maxInsetX);
  const insetY = Math.min(amount, maxInsetY);
  return {
    minX: bounds.minX + insetX,
    minY: bounds.minY + insetY,
    maxX: bounds.maxX - insetX,
    maxY: bounds.maxY - insetY,
  };
}

function validateBounds(bounds: Bounds): void {
  const values = [bounds.minX, bounds.minY, bounds.maxX, bounds.maxY];
  if (!values.every(Number.isFinite) || bounds.maxX <= bounds.minX || bounds.maxY <= bounds.minY) {
    throw new RangeError('Bounds must be finite and have positive width and height.');
  }
}

function validateParameters(
  entry: ReturnType<typeof getTiling>,
  parameters: PatternParameters
): void {
  for (const control of entry.controls) {
    const value = parameters[control.key] ?? control.defaultValue;
    if (control.kind === 'select') {
      if (typeof value !== 'string' || !control.options.some((option) => option.value === value)) {
        throw new RangeError(`Invalid ${control.key} inspection parameter.`);
      }
      continue;
    }
    if (
      typeof value !== 'number' || !Number.isFinite(value) ||
      value < control.min || value > control.max ||
      Math.abs((value - control.min) / control.step - Math.round((value - control.min) / control.step)) > 1e-8
    ) {
      throw new RangeError(`Invalid ${control.key} inspection parameter.`);
    }
  }
}

export async function inspectTiling(
  tiling: TilingType,
  bounds: Bounds,
  tileSize: number,
  parameters: PatternParameters = {},
  requestedSamples = DEFAULT_SAMPLES
): Promise<TilingInspection> {
  validateBounds(bounds);
  if (!Number.isFinite(tileSize) || tileSize <= 0) {
    throw new RangeError('Tile size must be a positive finite number.');
  }
  const patchArea = (bounds.maxX - bounds.minX) * (bounds.maxY - bounds.minY);
  if (patchArea / (tileSize ** 2) > MAX_INSPECTION_TILES) {
    throw new RangeError('Inspection patch exceeds the geometry budget.');
  }
  if (!Number.isInteger(requestedSamples) || requestedSamples < 1 || requestedSamples > MAX_SAMPLES) {
    throw new RangeError(`Sample count must be an integer from 1 to ${MAX_SAMPLES}.`);
  }

  const entry = getTiling(tiling);
  validateParameters(entry, parameters);
  const tiles = await entry.generate(bounds, tileSize, parameters);
  if (tiles.length > MAX_INSPECTION_TILES) {
    throw new RangeError(`Inspection is limited to ${MAX_INSPECTION_TILES} generated tiles.`);
  }

  const tolerance = Math.max(1e-8, tileSize * 1e-6);
  const core = insetBounds(bounds, tileSize * 0.5);
  const vertices = new Map<string, {
    point: Point;
    faces: { sideCount: number; angle: number; center: Point }[];
  }>();
  const edgeFaces = new Map<string, number>();
  const polygonCounts: Record<string, number> = {};
  let degenerateTileCount = 0;

  for (const tile of tiles) {
    const sideCount = tile.vertices.length;
    polygonCounts[String(sideCount)] = (polygonCounts[String(sideCount)] ?? 0) + 1;
    const area = signedArea(tile.vertices);
    if (Math.abs(area) <= tolerance * tolerance) {
      degenerateTileCount++;
      continue;
    }
    for (let i = 0; i < tile.vertices.length; i++) {
      const point = tile.vertices[i];
      const key = pointKey(point, tolerance);
      const vertex = vertices.get(key) ?? { point, faces: [] };
      vertex.faces.push({
        sideCount,
        angle: interiorAngle(tile.vertices, i),
        center: tile.center,
      });
      vertices.set(key, vertex);
      const next = tile.vertices[(i + 1) % tile.vertices.length];
      const keyOfEdge = edgeKey(point, next, tolerance);
      edgeFaces.set(keyOfEdge, (edgeFaces.get(keyOfEdge) ?? 0) + 1);
    }
  }

  let interiorVertexCount = 0;
  let angleSumFailureCount = 0;
  const angleSumFailures: { point: Point; angleSum: number }[] = [];
  const configurations = new Map<string, number>();
  vertices.forEach((vertex) => {
    const { point, faces } = vertex;
    const inside =
      point.x > core.minX && point.x < core.maxX &&
      point.y > core.minY && point.y < core.maxY;
    if (!inside) return;
    interiorVertexCount++;
    const orderedFaces = [...faces].sort((a, b) =>
      Math.atan2(a.center.y - point.y, a.center.x - point.x) -
      Math.atan2(b.center.y - point.y, b.center.x - point.x)
    );
    const configuration = canonicalCycle(orderedFaces.map((face) => String(face.sideCount)));
    configurations.set(configuration, (configurations.get(configuration) ?? 0) + 1);
    const angleSum = orderedFaces.reduce((sum, face) => sum + face.angle, 0);
    if (Math.abs(angleSum - 2 * Math.PI) > 1e-3) {
      angleSumFailureCount++;
      if (angleSumFailures.length < 20) {
        angleSumFailures.push({ point, angleSum: (angleSum * 180) / Math.PI });
      }
    }
  });

  let sharedEdgeCount = 0;
  let boundaryEdgeCount = 0;
  let nonManifoldEdgeCount = 0;
  const nonManifoldEdges: string[] = [];
  let unmatchedInteriorEdgeCount = 0;
  const unmatchedInteriorEdges: string[] = [];
  edgeFaces.forEach((faceCount, key) => {
    if (faceCount === 2) sharedEdgeCount++;
    else if (faceCount === 1) boundaryEdgeCount++;
    else {
      nonManifoldEdgeCount++;
      if (nonManifoldEdges.length < 20) nonManifoldEdges.push(`${key} shared by ${faceCount} tiles`);
    }
    if (faceCount === 2) return;
    const [aKey, bKey] = key.split('|');
    const [ax, ay] = aKey.split(',').map(Number);
    const [bx, by] = bKey.split(',').map(Number);
    const a = { x: ax * tolerance, y: ay * tolerance };
    const b = { x: bx * tolerance, y: by * tolerance };
    const midpoint = { x: (a.x + b.x) / 2, y: (a.y + b.y) / 2 };
    if (
      midpoint.x > core.minX && midpoint.x < core.maxX &&
      midpoint.y > core.minY && midpoint.y < core.maxY
    ) {
      unmatchedInteriorEdgeCount++;
      if (unmatchedInteriorEdges.length < 20) {
        unmatchedInteriorEdges.push(`${key} shared by ${faceCount} tiles`);
      }
    }
  });

  const coverage = checkCoverage(tiles, core, requestedSamples, tolerance * 10);
  const hasIssues =
    unmatchedInteriorEdgeCount > 0 ||
    nonManifoldEdgeCount > 0 ||
    degenerateTileCount > 0 ||
    angleSumFailureCount > 0 ||
    coverage.gaps.length > 0 ||
    coverage.overlaps.length > 0;
  const enoughSamples =
    coverage.sampled >= Math.ceil(requestedSamples * 0.8) &&
    interiorVertexCount > 0;
  return {
    schemaVersion: 1,
    tiling: {
      id: entry.id,
      name: entry.name,
      notation: entry.notation,
      periodic: entry.periodic,
    },
    request: {
      bounds,
      tileSize,
      parameters,
      coordinateTolerance: tolerance,
    },
    summary: {
      tileCount: tiles.length,
      polygonCounts,
      degenerateTileCount,
      vertexCount: vertices.size,
      interiorVertexCount,
      edgeCount: edgeFaces.size,
      sharedEdgeCount,
      boundaryEdgeCount,
      nonManifoldEdgeCount,
      unmatchedInteriorEdgeCount,
      vertexConfigurations: Array.from(configurations.entries())
        .map(([configuration, count]) => ({ configuration, count }))
        .sort((a, b) => a.configuration.localeCompare(b.configuration)),
      angleSumFailureCount,
    },
    coverage: {
      method: 'deterministic-sampling',
      requestedSamples,
      sampled: coverage.sampled,
      gapSampleCount: coverage.gaps.length,
      overlapSampleCount: coverage.overlaps.length,
      gapExamples: coverage.gaps.slice(0, 5),
      overlapExamples: coverage.overlaps.slice(0, 5),
    },
    diagnostics: {
      status: hasIssues ? 'issues-detected' : enoughSamples ? 'no-issues-detected' : 'inconclusive',
      backend: { ...REGISTRY_GENERATOR_BACKEND },
      unmatchedInteriorEdges,
      nonManifoldEdges,
      angleSumFailures,
    },
    limitations: [
      'No issues detected is not a proof that the infinite tiling has complete coverage or satisfies matching rules.',
      'Gap and overlap checks sample a finite patch; narrow or unsampled defects may be missed.',
      'Coordinates are grouped by rounding to the reported tolerance; inspect near-threshold geometry when diagnosing edge mismatches.',
      'Vertex configurations count polygon sides in cyclic order and do not identify symmetry orbits.',
      'Interior angle sums are a local finite-patch check and do not validate edge-matching rules.',
    ],
  };
}
