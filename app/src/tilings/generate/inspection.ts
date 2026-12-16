import { Point, Tile } from './polygon';
import { TilingType, PatternParameters } from './types';
import {
  Bounds,
  bbox,
  pointInPolygon,
  signedArea,
  triangulatePolygon,
} from './polygon';
import { getTiling } from './registry';
import {
  ActiveGeneratorBackend,
  REGISTRY_GENERATOR_BACKEND,
} from './boundary';

const MAX_INSPECTION_TILES = 10_000;
const DEFAULT_SAMPLES = 256;
const MAX_SAMPLES = 1_000;

export interface CoverageResult {
  sampled: number;
  nearEdgeSamples: number;
  gaps: Point[];
  overlaps: Point[];
}

export interface EdgeMatchResult {
  interiorEdges: number;
  mismatched: string[];
  sameDirection: string[];
}

export interface DeterministicGeometryResult {
  vertexClusterCount: number;
  maxClusterSpread: number;
  minClusterSeparation: number;
  vertexClusteringReliable: boolean;
  orientedEdgeMismatchCount: number;
  orientedEdgeMismatches: string[];
  tJunctionCount: number;
  areaExpected: number;
  areaMeasured: number;
  areaResidual: number;
  eulerCharacteristic: number;
  connectedComponents: number;
  holes: number;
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
    deterministic: DeterministicGeometryResult;
  };
  coverage: {
    method: 'deterministic-sampling';
    requestedSamples: number;
    sampled: number;
    nearEdgeSampleCount: number;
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
    deterministic: DeterministicGeometryResult;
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

function directedEdgeKey(a: Point, b: Point, epsilon: number): string {
  return `${pointKey(a, epsilon)}>${pointKey(b, epsilon)}`;
}

interface Cluster {
  point: Point;
  members: Point[];
}

interface ClusteredPoints {
  ids: number[];
  clusters: Cluster[];
  maxSpread: number;
  minSeparation: number;
}

function clusterPoints(points: Point[], epsilon: number, measureSeparation = true): ClusteredPoints {
  const parent = points.map((_, index) => index);
  const rank = points.map(() => 0);
  const find = (index: number): number => {
    let root = index;
    while (parent[root] !== root) root = parent[root];
    while (parent[index] !== index) {
      const next = parent[index];
      parent[index] = root;
      index = next;
    }
    return root;
  };
  const union = (left: number, right: number) => {
    let a = find(left);
    let b = find(right);
    if (a === b) return;
    if (rank[a] < rank[b]) [a, b] = [b, a];
    parent[b] = a;
    if (rank[a] === rank[b]) rank[a]++;
  };
  const cells = new Map<string, number[]>();
  const cellSize = epsilon;
  const cell = (point: Point) => [Math.floor(point.x / cellSize), Math.floor(point.y / cellSize)];
  for (let index = 0; index < points.length; index++) {
    const [cx, cy] = cell(points[index]);
    for (let dx = -1; dx <= 1; dx++) for (let dy = -1; dy <= 1; dy++) {
      const candidates = cells.get(`${cx + dx},${cy + dy}`) ?? [];
      for (const candidate of candidates) {
        if (Math.hypot(points[index].x - points[candidate].x, points[index].y - points[candidate].y) <= epsilon) {
          union(index, candidate);
        }
      }
    }
    const key = `${cx},${cy}`;
    const bucket = cells.get(key) ?? [];
    bucket.push(index);
    cells.set(key, bucket);
  }
  const clusterIndex = new Map<number, number>();
  const clusters: Cluster[] = [];
  const ids = points.map((point, index) => {
    const root = find(index);
    let cluster = clusterIndex.get(root);
    if (cluster === undefined) {
      cluster = clusters.length;
      clusterIndex.set(root, cluster);
      clusters.push({ point: { ...point }, members: [] });
    }
    clusters[cluster].members.push(point);
    return cluster;
  });
  let maxSpread = 0;
  for (const cluster of clusters) {
    let x = 0;
    let y = 0;
    for (const point of cluster.members) {
      x += point.x;
      y += point.y;
    }
    cluster.point = { x: x / cluster.members.length, y: y / cluster.members.length };
    for (const point of cluster.members) {
      maxSpread = Math.max(maxSpread, Math.hypot(point.x - cluster.point.x, point.y - cluster.point.y));
    }
  }
  let minSeparation = Infinity;
  for (let i = 0; measureSeparation && i < clusters.length; i++) {
    for (let j = i + 1; j < clusters.length; j++) {
      minSeparation = Math.min(minSeparation, Math.hypot(
        clusters[i].point.x - clusters[j].point.x,
        clusters[i].point.y - clusters[j].point.y,
      ));
    }
  }
  return { ids, clusters, maxSpread, minSeparation: Number.isFinite(minSeparation) ? minSeparation : Infinity };
}

function clippedPolygon(vertices: Point[], bounds: Bounds): Point[] {
  let polygon = vertices;
  const clip = (inside: (point: Point) => boolean, intersection: (a: Point, b: Point) => Point) => {
    const result: Point[] = [];
    for (let i = 0; i < polygon.length; i++) {
      const a = polygon[i];
      const b = polygon[(i + 1) % polygon.length];
      const aInside = inside(a);
      const bInside = inside(b);
      if (aInside !== bInside) result.push(intersection(a, b));
      if (bInside) result.push(b);
    }
    polygon = result;
  };
  const intersection = (a: Point, b: Point, coordinate: 'x' | 'y', value: number): Point => {
    const delta = b[coordinate] - a[coordinate];
    const t = delta === 0 ? 0 : (value - a[coordinate]) / delta;
    return { x: a.x + (b.x - a.x) * t, y: a.y + (b.y - a.y) * t };
  };
  clip((p) => p.x >= bounds.minX, (a, b) => intersection(a, b, 'x', bounds.minX));
  clip((p) => p.x <= bounds.maxX, (a, b) => intersection(a, b, 'x', bounds.maxX));
  clip((p) => p.y >= bounds.minY, (a, b) => intersection(a, b, 'y', bounds.minY));
  clip((p) => p.y <= bounds.maxY, (a, b) => intersection(a, b, 'y', bounds.maxY));
  return polygon;
}

export function analyzeDeterministicGeometry(
  tiles: Tile[],
  core: Bounds,
  tolerance: number,
): DeterministicGeometryResult {
  const points = tiles.flatMap((tile) => tile.vertices);
  const clustered = clusterPoints(points, tolerance);
  const edges = tiles.flatMap((tile) => tile.vertices.map((start, index) => ({
    start,
    end: tile.vertices[(index + 1) % tile.vertices.length],
    startIndex: 0,
    endIndex: 0,
    startId: 0,
    endId: 0,
    orientedStartId: 0,
    orientedEndId: 0,
  })));
  let pointOffset = 0;
  for (const tile of tiles) {
    for (let index = 0; index < tile.vertices.length; index++) {
      const edge = edges[pointOffset + index];
      edge.startIndex = pointOffset + index;
      edge.endIndex = pointOffset + ((index + 1) % tile.vertices.length);
      edge.startId = clustered.ids[edge.startIndex];
      edge.endId = clustered.ids[edge.endIndex];
      if (signedArea(tile.vertices) >= 0) {
        edge.orientedStartId = edge.startId;
        edge.orientedEndId = edge.endId;
      } else {
        edge.orientedStartId = edge.endId;
        edge.orientedEndId = edge.startId;
      }
    }
    pointOffset += tile.vertices.length;
  }
  const edgeGroups = new Map<string, { forward: number; reverse: number; edge: typeof edges[number] }>();
  for (const edge of edges) {
    if (edge.orientedStartId === edge.orientedEndId) continue;
    const low = Math.min(edge.orientedStartId, edge.orientedEndId);
    const high = Math.max(edge.orientedStartId, edge.orientedEndId);
    const key = `${low}|${high}`;
    const group = edgeGroups.get(key) ?? { forward: 0, reverse: 0, edge };
    if (edge.orientedStartId === low) group.forward++;
    else group.reverse++;
    edgeGroups.set(key, group);
  }
  const orientedEdgeMismatches: string[] = [];
  const tJunctions = new Set<string>();
  edgeGroups.forEach((group) => {
    const midpoint = {
      x: (group.edge.start.x + group.edge.end.x) / 2,
      y: (group.edge.start.y + group.edge.end.y) / 2,
    };
    const interior = midpoint.x > core.minX && midpoint.x < core.maxX &&
      midpoint.y > core.minY && midpoint.y < core.maxY;
    if (interior && (group.forward !== 1 || group.reverse !== 1)) {
      orientedEdgeMismatches.push(`${group.edge.startId}|${group.edge.endId}: ${group.forward}/${group.reverse}`);
    }
  });
  const typicalEdge = edges.length
    ? edges.reduce((sum, edge) => sum + Math.hypot(edge.end.x - edge.start.x, edge.end.y - edge.start.y), 0) / edges.length
    : tolerance;
  const junctionCellSize = Math.max(tolerance * 4, typicalEdge * 2);
  const vertexCells = new Map<string, number[]>();
  const cellOf = (point: Point) => [Math.floor(point.x / junctionCellSize), Math.floor(point.y / junctionCellSize)];
  const interiorClusters: number[] = [];
  for (let clusterId = 0; clusterId < clustered.clusters.length; clusterId++) {
    const point = clustered.clusters[clusterId].point;
    if (!(point.x > core.minX && point.x < core.maxX && point.y > core.minY && point.y < core.maxY)) continue;
    interiorClusters.push(clusterId);
    const [cx, cy] = cellOf(point);
    const key = `${cx},${cy}`;
    const bucket = vertexCells.get(key) ?? [];
    bucket.push(clusterId);
    vertexCells.set(key, bucket);
  }
  edgeGroups.forEach(({ edge }, key) => {
    const minX = Math.max(core.minX, Math.min(edge.start.x, edge.end.x) - tolerance);
    const maxX = Math.min(core.maxX, Math.max(edge.start.x, edge.end.x) + tolerance);
    const minY = Math.max(core.minY, Math.min(edge.start.y, edge.end.y) - tolerance);
    const maxY = Math.min(core.maxY, Math.max(edge.start.y, edge.end.y) + tolerance);
    if (minX > maxX || minY > maxY) return;
    const [cx0, cy0] = cellOf({ x: minX, y: minY });
    const [cx1, cy1] = cellOf({ x: maxX, y: maxY });
    let candidates: number[] = [];
    if ((cx1 - cx0 + 1) * (cy1 - cy0 + 1) > interiorClusters.length) {
      candidates = interiorClusters;
    } else {
      for (let cx = cx0; cx <= cx1; cx++) for (let cy = cy0; cy <= cy1; cy++) {
        candidates.push(...(vertexCells.get(`${cx},${cy}`) ?? []));
      }
    }
    candidates.forEach((clusterId) => {
      const point = clustered.clusters[clusterId].point;
      if (edge.startId === clusterId || edge.endId === clusterId) return;
      const distance = distToSegment(point, edge.start, edge.end);
      const length = Math.hypot(edge.end.x - edge.start.x, edge.end.y - edge.start.y);
      const projection = length === 0 ? 0 :
        ((point.x - edge.start.x) * (edge.end.x - edge.start.x) +
          (point.y - edge.start.y) * (edge.end.y - edge.start.y)) / (length * length);
      if (distance <= tolerance && projection > tolerance / Math.max(length, tolerance) &&
          projection < 1 - tolerance / Math.max(length, tolerance)) {
        tJunctions.add(`${clusterId}|${key}`);
      }
    });
  });
  const areaExpected = (core.maxX - core.minX) * (core.maxY - core.minY);
  const clippedFaces = tiles
    .flatMap((tile) => triangulatePolygon(tile.vertices).map((triangle) => clippedPolygon(triangle, core)))
    .filter((polygon) => polygon.length >= 3 && Math.abs(signedArea(polygon)) > tolerance * tolerance);
  const clippedPoints = clippedFaces.flatMap((polygon) => polygon);
  const areaMeasured = clippedFaces.reduce((sum, polygon) => sum + Math.abs(signedArea(polygon)), 0);
  const clippedClusters = clusterPoints(clippedPoints, tolerance, false);
  const clippedCells = new Map<string, number[]>();
  clippedClusters.clusters.forEach(({ point }, id) => {
    const [cx, cy] = cellOf(point);
    const key = `${cx},${cy}`;
    const bucket = clippedCells.get(key) ?? [];
    bucket.push(id);
    clippedCells.set(key, bucket);
  });
  const clippedEdgeIds = new Set<string>();
  const clippedVertexIds = new Set<number>();
  const parents = clippedClusters.clusters.map((_, id) => id);
  const root = (id: number): number => {
    while (parents[id] !== id) {
      parents[id] = parents[parents[id]];
      id = parents[id];
    }
    return id;
  };
  let faceCount = 0;
  let clippedPointOffset = 0;
  for (const polygon of clippedFaces) {
    const ring = clippedClusters.ids.slice(clippedPointOffset, clippedPointOffset + polygon.length)
      .filter((id, i, ids) => id !== ids[(i + 1) % ids.length]);
    clippedPointOffset += polygon.length;
    if (new Set(ring).size < 3) continue;
    faceCount++;
    for (let index = 0; index < ring.length; index++) {
      const startId = ring[index];
      const endId = ring[(index + 1) % ring.length];
      const a = clippedClusters.clusters[startId].point;
      const b = clippedClusters.clusters[endId].point;
      const [cx0, cy0] = cellOf({ x: Math.min(a.x, b.x) - tolerance, y: Math.min(a.y, b.y) - tolerance });
      const [cx1, cy1] = cellOf({ x: Math.max(a.x, b.x) + tolerance, y: Math.max(a.y, b.y) + tolerance });
      const candidates: number[] = [];
      for (let cx = cx0; cx <= cx1; cx++) for (let cy = cy0; cy <= cy1; cy++) {
        candidates.push(...(clippedCells.get(`${cx},${cy}`) ?? []));
      }
      const dx = b.x - a.x, dy = b.y - a.y;
      const lengthSq = dx * dx + dy * dy;
      const split = [{ id: startId, t: 0 }, { id: endId, t: 1 }];
      for (const id of candidates) {
        if (id === startId || id === endId) continue;
        const point = clippedClusters.clusters[id].point;
        const t = ((point.x - a.x) * dx + (point.y - a.y) * dy) / lengthSq;
        if (t > 0 && t < 1 && distToSegment(point, a, b) <= tolerance) split.push({ id, t });
      }
      // Collinear ear-clipping vertices and rectangle intersections must subdivide both incident faces.
      split.sort((left, right) => left.t - right.t);
      for (let i = 1; i < split.length; i++) {
        const left = split[i - 1].id, right = split[i].id;
        clippedVertexIds.add(left);
        clippedVertexIds.add(right);
        clippedEdgeIds.add(`${Math.min(left, right)}|${Math.max(left, right)}`);
        parents[root(left)] = root(right);
      }
    }
  }
  const eulerCharacteristic = clippedVertexIds.size - clippedEdgeIds.size + faceCount;
  const components = new Set<number>();
  clippedVertexIds.forEach((id) => components.add(root(id)));
  const connectedComponents = components.size;
  const holes = Math.max(0, connectedComponents - eulerCharacteristic);
  return {
    vertexClusterCount: clustered.clusters.length,
    maxClusterSpread: clustered.maxSpread,
    minClusterSeparation: clustered.minSeparation,
    vertexClusteringReliable: clustered.maxSpread <= tolerance && clustered.minSeparation > tolerance * 2,
    orientedEdgeMismatchCount: orientedEdgeMismatches.length,
    orientedEdgeMismatches: orientedEdgeMismatches.slice(0, 20),
    tJunctionCount: tJunctions.size,
    areaExpected,
    areaMeasured,
    areaResidual: areaMeasured - areaExpected,
    eulerCharacteristic,
    connectedComponents,
    holes,
  };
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
  let nearEdgeSamples = 0;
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
      if (minEdgeDistance(p, t) < edgeEpsilon) nearEdge = true;
      if (pointInPolygon(p, t.vertices)) count++;
    }
    sampled++;
    if (nearEdge) nearEdgeSamples++;
    if (count === 0) gaps.push(p);
    if (count > 1) overlaps.push(p);
  }
  return { sampled, nearEdgeSamples, gaps, overlaps };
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
  const directions = new Map<string, number>();
  for (const tile of tiles) {
    const v = tile.vertices;
    for (let i = 0; i < v.length; i++) {
      const key = edgeKey(v[i], v[(i + 1) % v.length], epsilon);
      counts.set(key, (counts.get(key) || 0) + 1);
      const directed = directedEdgeKey(v[i], v[(i + 1) % v.length], epsilon);
      directions.set(directed, (directions.get(directed) || 0) + 1);
    }
  }
  let interiorEdges = 0;
  const mismatched: string[] = [];
  const sameDirection: string[] = [];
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
      if ((directions.get(directedEdgeKey(b, a, epsilon)) || 0) !== 1) {
        sameDirection.push(`edge (${a.x.toFixed(3)},${a.y.toFixed(3)})-(${b.x.toFixed(3)},${b.y.toFixed(3)}) has no reverse partner`);
      }
    }
  }
  return { interiorEdges, mismatched, sameDirection };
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
  const deterministic = analyzeDeterministicGeometry(tiles, core, tolerance);
  const areaTolerance = tolerance * Math.max(
    1,
    (core.maxX - core.minX) + (core.maxY - core.minY),
  ) * 4;
  const hasIssues =
    unmatchedInteriorEdgeCount > 0 ||
    nonManifoldEdgeCount > 0 ||
    degenerateTileCount > 0 ||
    angleSumFailureCount > 0 ||
    deterministic.orientedEdgeMismatchCount > 0 ||
    deterministic.tJunctionCount > 0 ||
    !deterministic.vertexClusteringReliable ||
    Math.abs(deterministic.areaResidual) > areaTolerance ||
    deterministic.holes > 0 ||
    deterministic.connectedComponents !== 1 ||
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
      parameters: Object.fromEntries(entry.controls.map((control) =>
        [control.key, parameters[control.key] ?? control.defaultValue])) as PatternParameters,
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
      deterministic,
    },
    coverage: {
      method: 'deterministic-sampling',
      requestedSamples,
      sampled: coverage.sampled,
      nearEdgeSampleCount: coverage.nearEdgeSamples,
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
      deterministic,
    },
    limitations: [
      'No issues detected is not a proof that the infinite tiling has complete coverage or satisfies matching rules.',
      'Gap and overlap checks sample a finite patch; defects below the coordinate tolerance may be missed.',
      'Vertex clusters are certified only when their spread is below the tolerance and distinct clusters are separated by more than twice the tolerance.',
      'Vertex configurations count polygon sides in cyclic order and do not identify symmetry orbits.',
      'Interior angle sums are a local finite-patch check and do not validate edge-matching rules.',
      'Area and Euler checks use a triangulated patch clipped to the core rectangle; invalid edge incidence or overlaps prevent interpreting it as a planar tiling.',
    ],
  };
}
