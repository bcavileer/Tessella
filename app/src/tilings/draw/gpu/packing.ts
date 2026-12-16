import { positionHash, positionHashAt } from '@/tilings/scene/color';
import { SceneGeometrySource, FlatBufferSceneGeometrySource } from '@/tilings/scene/visible-geometry';
import { RenderOptions } from '@/tilings/scene/state';
import { effectivePan } from '@/tilings/scene/view-transform';
import { sceneTileColor, sceneTileColorAt } from '@/tilings/scene/color';
import { forEachGeneratorRecord } from '@/tilings/generate/boundary';
import type { Point } from '@/tilings/generate/polygon';
import { performanceCapture } from '../performance-capture';
import { gpuExperiments } from './experiments';
import { EDGE_KEY_LIMIT, EDGE_KEY_SCALE } from './edge-keys';
import { signedArea, triangulatePolygon } from '@/tilings/generate/polygon';
import { rgbToHsl } from './color';
import { EDGE_FLOATS, VERTEX_FLOATS } from './layout';
import type { DrawRun, PackedScene } from './types';

export function packedSceneBytes(packed: PackedScene): number {
  return packed.vertices.byteLength + packed.edges.byteLength;
}

type DrawRanges = Omit<PackedScene, 'vertices' | 'edges'>;

// Renderers keep only draw ranges so uploaded vertex data can be garbage-collected.
export function drawRanges(packed: PackedScene): DrawRanges {
  return {
    triangleVertexCount: packed.triangleVertexCount,
    edgeCount: packed.edgeCount,
    chunkBounds: packed.chunkBounds,
    chunkRanges: packed.chunkRanges,
    origin: packed.origin,
  };
}

/**
 * Returns merged runs of chunks that overlap the viewport for this frame.
 * Uses the shader transform and a separating-axis test on both rectangles.
 */
export function visibleDrawRuns(
  geometry: DrawRanges, options: RenderOptions, width: number, height: number,
): DrawRun[] {
  const theta = (options.rotation + (options.motion?.rotate ? options.motion.rotationPhase * 360 : 0)) * Math.PI / 180;
  const cos = Math.cos(theta);
  const sin = Math.sin(theta);
  const pan = effectivePan(options);
  const zoom = options.zoomLevel;
  // Covers half the widest line quad plus antialiasing in CSS pixels.
  const pad = options.renderStyle.gridWidth + 4;
  const cx = width / 2;
  const cy = height / 2;
  let viewMinX = Infinity;
  let viewMinY = Infinity;
  let viewMaxX = -Infinity;
  let viewMaxY = -Infinity;
  for (const [sx, sy] of [[-pad, -pad], [width + pad, -pad], [width + pad, height + pad], [-pad, height + pad]]) {
    const dx = (sx - cx) / zoom;
    const dy = (sy - cy) / zoom;
    const x = dx * cos + dy * sin + cx - pan.x;
    const y = -dx * sin + dy * cos + cy - pan.y;
    viewMinX = Math.min(viewMinX, x);
    viewMinY = Math.min(viewMinY, y);
    viewMaxX = Math.max(viewMaxX, x);
    viewMaxY = Math.max(viewMaxY, y);
  }
  const { chunkBounds: bounds, chunkRanges: ranges } = geometry;
  const runs: DrawRun[] = [];
  let open: DrawRun | null = null;
  for (let chunk = 0; chunk * 4 < ranges.length; chunk++) {
    const r = chunk * 4;
    if (ranges[r + 1] === 0 && ranges[r + 3] === 0) continue;
    const minX = bounds[r];
    const minY = bounds[r + 1];
    const maxX = bounds[r + 2];
    const maxY = bounds[r + 3];
    let visible = minX <= viewMaxX && maxX >= viewMinX && minY <= viewMaxY && maxY >= viewMinY;
    if (visible) {
      let screenMinX = Infinity;
      let screenMinY = Infinity;
      let screenMaxX = -Infinity;
      let screenMaxY = -Infinity;
      for (const [wx, wy] of [[minX, minY], [maxX, minY], [maxX, maxY], [minX, maxY]]) {
        const dx = wx - cx + pan.x;
        const dy = wy - cy + pan.y;
        const x = (dx * cos - dy * sin) * zoom + cx;
        const y = (dx * sin + dy * cos) * zoom + cy;
        screenMinX = Math.min(screenMinX, x);
        screenMinY = Math.min(screenMinY, y);
        screenMaxX = Math.max(screenMaxX, x);
        screenMaxY = Math.max(screenMaxY, y);
      }
      visible = screenMinX <= width + pad && screenMaxX >= -pad && screenMinY <= height + pad && screenMaxY >= -pad;
    }
    if (!visible) {
      open = null;
      continue;
    }
    if (open) {
      open.vertexCount += ranges[r + 1];
      open.edgeCount += ranges[r + 3];
    } else {
      open = { firstVertex: ranges[r], vertexCount: ranges[r + 1], firstEdge: ranges[r + 2], edgeCount: ranges[r + 3] };
      runs.push(open);
    }
  }
  return runs;
}

function writeVertex(
  destination: Float32Array,
  offset: number,
  x: number,
  y: number,
  hsl: [number, number, number],
  colorOffset: number,
): number {
  destination[offset] = x;
  destination[offset + 1] = y;
  destination[offset + 2] = hsl[0];
  destination[offset + 3] = hsl[1];
  destination[offset + 4] = hsl[2];
  destination[offset + 5] = colorOffset;
  return offset + VERTEX_FLOATS;
}

// Mirrors triangulatePolygon: ear clipping yields n - 2 triangles or throws.
function polygonTriangleCount(points: Point[]): number {
  if (points.length < 3) return 0;
  if (points.length === 3) return 1;
  return Math.abs(signedArea(points)) < 1e-8 ? 0 : points.length - 2;
}

// Shared tile edges are drawn once. Endpoints are snapped to this grid to match neighbours;
// a missed match only draws that edge twice, as every edge was before.
class EdgeSet {
  private readonly slots: Int32Array;
  private readonly keys: Int32Array;
  private readonly mask: number;
  private size = 0;

  constructor(capacity: number) {
    let slots = 16;
    while (slots < capacity * 2) slots *= 2;
    this.slots = new Int32Array(slots).fill(-1);
    this.keys = new Int32Array(Math.max(1, capacity) * 4);
    this.mask = slots - 1;
  }

  /** Returns true the first time an undirected edge is seen. */
  add(startX: number, startY: number, endX: number, endY: number): boolean {
    let ax = Math.round(startX * EDGE_KEY_SCALE);
    let ay = Math.round(startY * EDGE_KEY_SCALE);
    let bx = Math.round(endX * EDGE_KEY_SCALE);
    let by = Math.round(endY * EDGE_KEY_SCALE);
    if (Math.max(Math.abs(ax), Math.abs(ay), Math.abs(bx), Math.abs(by)) > EDGE_KEY_LIMIT) return true;
    if (bx < ax || (bx === ax && by < ay)) {
      [ax, bx] = [bx, ax];
      [ay, by] = [by, ay];
    }
    let hash = Math.imul(ax, 0x9e3779b1) ^ Math.imul(ay, 0x85ebca77) ^
      Math.imul(bx, 0xc2b2ae3d) ^ Math.imul(by, 0x27d4eb2f);
    hash = Math.imul(hash ^ (hash >>> 15), 0x2c1b3c6d);
    let slot = (hash ^ (hash >>> 13)) & this.mask;
    const keys = this.keys;
    for (;;) {
      const index = this.slots[slot];
      if (index < 0) break;
      const k = index * 4;
      if (keys[k] === ax && keys[k + 1] === ay && keys[k + 2] === bx && keys[k + 3] === by) return false;
      slot = (slot + 1) & this.mask;
    }
    const k = this.size * 4;
    keys[k] = ax;
    keys[k + 1] = ay;
    keys[k + 2] = bx;
    keys[k + 3] = by;
    this.slots[slot] = this.size++;
    return true;
  }
}

const MAX_CHUNKS_PER_AXIS = 32;
const TILES_PER_CHUNK = 64;

function flatCenter(values: Float64Array, offset: number, count: number, center: Float64Array): void {
  let x = 0;
  let y = 0;
  for (let index = 0; index < count; index++) {
    x += values[offset + index * 2];
    y += values[offset + index * 2 + 1];
  }
  center[0] = x / count;
  center[1] = y / count;
}

function flatX(values: Float64Array, offset: number, index: number, centerX: number, factor: number): number {
  const x = values[offset + index * 2];
  return centerX + (x - centerX) * factor;
}

function flatY(values: Float64Array, offset: number, index: number, centerY: number, factor: number): number {
  const y = values[offset + index * 2 + 1];
  return centerY + (y - centerY) * factor;
}

function flatSignedArea(
  values: Float64Array, offset: number, count: number, centerX: number, centerY: number, factor: number,
): number {
  let area = 0;
  const originX = flatX(values, offset, 0, centerX, factor);
  const originY = flatY(values, offset, 0, centerY, factor);
  for (let index = 0; index < count; index++) {
    const next = (index + 1) % count;
    const ax = flatX(values, offset, index, centerX, factor) - originX;
    const ay = flatY(values, offset, index, centerY, factor) - originY;
    const bx = flatX(values, offset, next, centerX, factor) - originX;
    const by = flatY(values, offset, next, centerY, factor) - originY;
    area += ax * by - bx * ay;
  }
  return area / 2;
}

function flatCross(
  values: Float64Array, offset: number, a: number, b: number, c: number,
  centerX: number, centerY: number, factor: number,
): number {
  const ax = flatX(values, offset, a, centerX, factor);
  const ay = flatY(values, offset, a, centerY, factor);
  const bx = flatX(values, offset, b, centerX, factor);
  const by = flatY(values, offset, b, centerY, factor);
  const cx = flatX(values, offset, c, centerX, factor);
  const cy = flatY(values, offset, c, centerY, factor);
  return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax);
}

function flatPointInTriangle(
  values: Float64Array, offset: number, point: number, a: number, b: number, c: number,
  orientation: number, centerX: number, centerY: number, factor: number,
): boolean {
  return orientation * flatCross(values, offset, a, b, point, centerX, centerY, factor) >= 0 &&
    orientation * flatCross(values, offset, b, c, point, centerX, centerY, factor) >= 0 &&
    orientation * flatCross(values, offset, c, a, point, centerX, centerY, factor) >= 0;
}

function triangulateFlatPolygon(
  values: Float64Array, offset: number, count: number, centerX: number, centerY: number, factor: number,
  remaining: Int32Array, triangles: Uint32Array,
): number {
  if (count < 3) return 0;
  if (count === 3) {
    triangles[0] = 0;
    triangles[1] = 1;
    triangles[2] = 2;
    return 3;
  }
  const area = flatSignedArea(values, offset, count, centerX, centerY, factor);
  if (Math.abs(area) < 1e-8) return 0;
  const orientation = Math.sign(area);
  for (let index = 0; index < count; index++) remaining[index] = index;
  let remainingCount = count;
  let outputCount = 0;
  while (remainingCount > 3) {
    let clipped = false;
    for (let index = 0; index < remainingCount; index++) {
      const previous = remaining[(index + remainingCount - 1) % remainingCount];
      const current = remaining[index];
      const next = remaining[(index + 1) % remainingCount];
      if (orientation * flatCross(values, offset, previous, current, next, centerX, centerY, factor) <= 1e-8) continue;
      let containsPoint = false;
      for (let candidate = 0; candidate < remainingCount; candidate++) {
        const point = remaining[candidate];
        if (point !== previous && point !== current && point !== next &&
            flatPointInTriangle(values, offset, point, previous, current, next, orientation,
              centerX, centerY, factor)) {
          containsPoint = true;
          break;
        }
      }
      if (containsPoint) continue;
      triangles[outputCount++] = previous;
      triangles[outputCount++] = current;
      triangles[outputCount++] = next;
      remaining.copyWithin(index, index + 1, remainingCount);
      remainingCount--;
      clipped = true;
      break;
    }
    if (!clipped) throw new Error('Unable to triangulate a non-convex tile.');
  }
  triangles[outputCount++] = remaining[0];
  triangles[outputCount++] = remaining[1];
  triangles[outputCount++] = remaining[2];
  return outputCount;
}

function writeVertexValues(
  destination: Float32Array, offset: number, x: number, y: number,
  hsl: [number, number, number], colorOffset: number,
): number {
  destination[offset] = x;
  destination[offset + 1] = y;
  destination[offset + 2] = hsl[0];
  destination[offset + 3] = hsl[1];
  destination[offset + 4] = hsl[2];
  destination[offset + 5] = colorOffset;
  return offset + VERTEX_FLOATS;
}

function packFlatBufferScene(
  scene: FlatBufferSceneGeometrySource, options: RenderOptions, gridDedup: boolean, origin: Point, started: number | null,
): PackedScene {
  const values = scene.flatBuffer;
  const request = scene.generatorRequest;
  const staticOptions: RenderOptions = options.motion
    ? { ...options, motion: { ...options.motion, colors: 'off', colorPhase: 0 } }
    : options;
  const gridVisible = options.renderStyle.gridVisible;
  const center = new Float64Array(2);
  let sceneMinX = Infinity;
  let sceneMinY = Infinity;
  let sceneMaxX = -Infinity;
  let sceneMaxY = -Infinity;
  let edgeCapacity = 0;
  let maxVertexCount = 0;
  let tileIndex = 0;
  forEachGeneratorRecord(values, request, (offset, count) => {
    flatCenter(values, offset, count, center);
    const centerX = center[0];
    const centerY = center[1];
    sceneMinX = Math.min(sceneMinX, centerX);
    sceneMinY = Math.min(sceneMinY, centerY);
    sceneMaxX = Math.max(sceneMaxX, centerX);
    sceneMaxY = Math.max(sceneMaxY, centerY);
    if (gridVisible) edgeCapacity += count;
    maxVertexCount = Math.max(maxVertexCount, count);
    tileIndex++;
  });
  if (tileIndex !== scene.length) throw new Error('Flat geometry record count changed during GPU packing.');

  const perAxis = Math.max(1, Math.min(MAX_CHUNKS_PER_AXIS, Math.ceil(Math.sqrt(scene.length / TILES_PER_CHUNK))));
  const chunkCount = perAxis * perAxis;
  const cellWidth = (sceneMaxX - sceneMinX) / perAxis || 1;
  const cellHeight = (sceneMaxY - sceneMinY) / perAxis || 1;
  const chunkOf = new Uint16Array(scene.length);
  const chunkBounds = new Float64Array(chunkCount * 4);
  for (let chunk = 0; chunk < chunkCount; chunk++) {
    chunkBounds.set([Infinity, Infinity, -Infinity, -Infinity], chunk * 4);
  }
  const chunkRanges = new Uint32Array(chunkCount * 4);
  const edgeSet = gridVisible ? new EdgeSet(gridDedup ? edgeCapacity : 0) : null;
  const ownedEdges = new Uint8Array(edgeCapacity);
  const factor = 1 - scene.groutSpacing;
  let edgeSlot = 0;
  let triangleVertexCount = 0;
  let edgeCount = 0;
  tileIndex = 0;
  forEachGeneratorRecord(values, request, (offset, count, kind) => {
    flatCenter(values, offset, count, center);
    const centerX = center[0];
    const centerY = center[1];
    const column = Math.min(perAxis - 1, Math.floor((centerX - sceneMinX) / cellWidth));
    const row = Math.min(perAxis - 1, Math.floor((centerY - sceneMinY) / cellHeight));
    const chunk = row * perAxis + column;
    chunkOf[tileIndex++] = chunk;
    const boundsOffset = chunk * 4;
    let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
    for (let index = 0; index < count; index++) {
      const x = values[offset + index * 2];
      const y = values[offset + index * 2 + 1];
      if (x < minX) minX = x;
      if (y < minY) minY = y;
      if (x > maxX) maxX = x;
      if (y > maxY) maxY = y;
    }
    chunkBounds[boundsOffset] = Math.min(chunkBounds[boundsOffset], minX);
    chunkBounds[boundsOffset + 1] = Math.min(chunkBounds[boundsOffset + 1], minY);
    chunkBounds[boundsOffset + 2] = Math.max(chunkBounds[boundsOffset + 2], maxX);
    chunkBounds[boundsOffset + 3] = Math.max(chunkBounds[boundsOffset + 3], maxY);
    let tileTriangles = 0;
    if (count === 3) tileTriangles = 3;
    else if (count > 3 && Math.abs(flatSignedArea(values, offset, count, centerX, centerY, factor)) >= 1e-8) {
      tileTriangles = (count - 2) * 3;
    }
    let tileEdges = 0;
    if (edgeSet) {
      for (let index = 0; index < count; index++, edgeSlot++) {
        const next = (index + 1) % count;
        const ax = values[offset + index * 2];
        const ay = values[offset + index * 2 + 1];
        const bx = values[offset + next * 2];
        const by = values[offset + next * 2 + 1];
        if (Math.hypot(bx - ax, by - ay) === 0 || (gridDedup && !edgeSet.add(ax, ay, bx, by))) continue;
        ownedEdges[edgeSlot] = 1;
        tileEdges++;
      }
    }
    chunkRanges[boundsOffset + 1] += tileTriangles;
    chunkRanges[boundsOffset + 3] += tileEdges;
    triangleVertexCount += tileTriangles;
    edgeCount += tileEdges;
  });

  const vertexCursor = new Uint32Array(chunkCount);
  const edgeCursor = new Uint32Array(chunkCount);
  for (let chunk = 0, vertex = 0, edge = 0; chunk < chunkCount; chunk++) {
    const offset = chunk * 4;
    chunkRanges[offset] = vertex;
    chunkRanges[offset + 2] = edge;
    vertexCursor[chunk] = vertex * VERTEX_FLOATS;
    edgeCursor[chunk] = edge * EDGE_FLOATS;
    vertex += chunkRanges[offset + 1];
    edge += chunkRanges[offset + 3];
  }

  const output = new Float32Array(triangleVertexCount * VERTEX_FLOATS);
  const edges = new Float32Array(edgeCount * EDGE_FLOATS);
  const colors = new Map<string, [number, number, number]>();
  const remaining = new Int32Array(maxVertexCount);
  const triangles = new Uint32Array(Math.max(0, maxVertexCount - 2) * 3);
  edgeSlot = 0;
  tileIndex = 0;
  forEachGeneratorRecord(values, request, (offset, count, kind) => {
    flatCenter(values, offset, count, center);
    const centerX = center[0];
    const centerY = center[1];
    const chunk = chunkOf[tileIndex++];
    const color = sceneTileColorAt(staticOptions, centerX, centerY, kind);
    let hsl = colors.get(color);
    if (!hsl) {
      hsl = rgbToHsl(color);
      if (colors.size < 256) colors.set(color, hsl);
    }
    const colorOffset = positionHashAt(centerX, centerY) / 0x100000000;
    let filled = vertexCursor[chunk];
    const triangleCount = triangulateFlatPolygon(values, offset, count, centerX, centerY, factor, remaining, triangles);
    for (let index = 0; index < triangleCount; index++) {
      const vertex = triangles[index];
      filled = writeVertexValues(
        output, filled, flatX(values, offset, vertex, centerX, factor) - origin.x,
        flatY(values, offset, vertex, centerY, factor) - origin.y, hsl, colorOffset,
      );
    }
    vertexCursor[chunk] = filled;
    if (gridVisible) {
      let edgeOffset = edgeCursor[chunk];
      for (let index = 0; index < count; index++, edgeSlot++) {
        if (!ownedEdges[edgeSlot]) continue;
        const next = (index + 1) % count;
        edges[edgeOffset] = values[offset + index * 2] - origin.x;
        edges[edgeOffset + 1] = values[offset + index * 2 + 1] - origin.y;
        edges[edgeOffset + 2] = values[offset + next * 2] - origin.x;
        edges[edgeOffset + 3] = values[offset + next * 2 + 1] - origin.y;
        edgeOffset += EDGE_FLOATS;
      }
      edgeCursor[chunk] = edgeOffset;
    }
  });
  for (let chunk = 0; chunk < chunkCount; chunk++) {
    const offset = chunk * 4;
    if (vertexCursor[chunk] !== (chunkRanges[offset] + chunkRanges[offset + 1]) * VERTEX_FLOATS ||
        edgeCursor[chunk] !== (chunkRanges[offset + 2] + chunkRanges[offset + 3]) * EDGE_FLOATS) {
      throw new Error('GPU scene packing wrote an unexpected number of vertices.');
    }
  }

  const result = { vertices: output, triangleVertexCount, edges, edgeCount, chunkBounds, chunkRanges, origin };
  if (started !== null) performanceCapture.event('geometry-packing', {
    durationMs: performance.now() - started,
    detail: {
      thread: 'main', tiles: scene.length, bytes: packedSceneBytes(result),
      triangleVertices: result.triangleVertexCount, gridEdges: result.edgeCount, chunks: chunkCount,
      gridDedup: gridDedup ? 1 : 0,
    },
  }, performance.timeOrigin + started);
  return result;
}

function isFlatBufferSceneSource(scene: SceneGeometrySource): scene is FlatBufferSceneGeometrySource {
  return 'flatBuffer' in scene && 'generatorRequest' in scene && 'groutSpacing' in scene;
}

// Sizes the output first so large scenes never build intermediate JavaScript number arrays.
// Tiles are grouped into spatial chunks so renderers can skip off-screen geometry.
export function packScene(
  scene: SceneGeometrySource, options: RenderOptions, gridDedup = gpuExperiments.gridDedup,
  origin: Point = { x: 0, y: 0 },
): PackedScene {
  const started = performanceCapture.isRecording() ? performance.now() : null;
  if (isFlatBufferSceneSource(scene)) return packFlatBufferScene(scene, options, gridDedup, origin, started);
  const staticOptions: RenderOptions = options.motion
    ? { ...options, motion: { ...options.motion, colors: 'off', colorPhase: 0 } }
    : options;
  const gridVisible = options.renderStyle.gridVisible;

  let sceneMinX = Infinity;
  let sceneMinY = Infinity;
  let sceneMaxX = -Infinity;
  let sceneMaxY = -Infinity;
  scene.forEach(({ tile }) => {
    sceneMinX = Math.min(sceneMinX, tile.center.x);
    sceneMinY = Math.min(sceneMinY, tile.center.y);
    sceneMaxX = Math.max(sceneMaxX, tile.center.x);
    sceneMaxY = Math.max(sceneMaxY, tile.center.y);
  });
  const perAxis = Math.max(1, Math.min(MAX_CHUNKS_PER_AXIS, Math.ceil(Math.sqrt(scene.length / TILES_PER_CHUNK))));
  const chunkCount = perAxis * perAxis;
  const cellWidth = (sceneMaxX - sceneMinX) / perAxis || 1;
  const cellHeight = (sceneMaxY - sceneMinY) / perAxis || 1;
  const chunkOf = new Uint16Array(scene.length);
  const chunkBounds = new Float64Array(chunkCount * 4);
  for (let chunk = 0; chunk < chunkCount; chunk++) {
    chunkBounds.set([Infinity, Infinity, -Infinity, -Infinity], chunk * 4);
  }
  const chunkRanges = new Uint32Array(chunkCount * 4);

  let edgeCapacity = 0;
  if (gridVisible) scene.forEach(({ tile }) => { edgeCapacity += tile.vertices.length; });
  const edgeSet = gridVisible ? new EdgeSet(gridDedup ? edgeCapacity : 0) : null;
  // One flag per tile edge, in packing order: whether this tile owns (draws) the edge.
  const ownedEdges = new Uint8Array(edgeCapacity);
  let edgeSlot = 0;

  let triangleVertexCount = 0;
  let edgeCount = 0;
  scene.forEach(({ tile, vertices }, index) => {
    const column = Math.min(perAxis - 1, Math.floor((tile.center.x - sceneMinX) / cellWidth));
    const row = Math.min(perAxis - 1, Math.floor((tile.center.y - sceneMinY) / cellHeight));
    const chunk = row * perAxis + column;
    chunkOf[index] = chunk;
    const b = chunk * 4;
    // Original tile outlines bound both grout-shrunk fills and grid lines.
    for (const point of tile.vertices) {
      if (point.x < chunkBounds[b]) chunkBounds[b] = point.x;
      if (point.y < chunkBounds[b + 1]) chunkBounds[b + 1] = point.y;
      if (point.x > chunkBounds[b + 2]) chunkBounds[b + 2] = point.x;
      if (point.y > chunkBounds[b + 3]) chunkBounds[b + 3] = point.y;
    }
    const tileVertices = polygonTriangleCount(vertices) * 3;
    let tileEdges = 0;
    if (edgeSet) {
      for (let i = 0; i < tile.vertices.length; i++, edgeSlot++) {
        const a = tile.vertices[i];
        const b = tile.vertices[(i + 1) % tile.vertices.length];
        if (Math.hypot(b.x - a.x, b.y - a.y) === 0 ||
            (gridDedup && !edgeSet.add(a.x, a.y, b.x, b.y))) continue;
        ownedEdges[edgeSlot] = 1;
        tileEdges++;
      }
    }
    chunkRanges[b + 1] += tileVertices;
    chunkRanges[b + 3] += tileEdges;
    triangleVertexCount += tileVertices;
    edgeCount += tileEdges;
  });
  const vertexCursor = new Uint32Array(chunkCount);
  const edgeCursor = new Uint32Array(chunkCount);
  for (let chunk = 0, vertex = 0, edge = 0; chunk < chunkCount; chunk++) {
    const b = chunk * 4;
    chunkRanges[b] = vertex;
    chunkRanges[b + 2] = edge;
    vertexCursor[chunk] = vertex * VERTEX_FLOATS;
    edgeCursor[chunk] = edge * EDGE_FLOATS;
    vertex += chunkRanges[b + 1];
    edge += chunkRanges[b + 3];
  }

  const output = new Float32Array(triangleVertexCount * VERTEX_FLOATS);
  const edges = new Float32Array(edgeCount * EDGE_FLOATS);
  const colors = new Map<string, [number, number, number]>();
  edgeSlot = 0;
  scene.forEach(({ tile, vertices }, index) => {
    const chunk = chunkOf[index];
    const color = sceneTileColor(staticOptions, tile);
    let hsl = colors.get(color);
    if (!hsl) {
      hsl = rgbToHsl(color);
      // Bound cache growth for spatial gradients with many distinct colors.
      if (colors.size < 256) colors.set(color, hsl);
    }
    const colorOffset = positionHash(tile.center) / 0x100000000;
    let filled = vertexCursor[chunk];
    for (const triangle of triangulatePolygon(vertices)) {
      for (const point of triangle) filled = writeVertex(output, filled, point.x - origin.x, point.y - origin.y, hsl, colorOffset);
    }
    vertexCursor[chunk] = filled;
    if (gridVisible) {
      let edgeOffset = edgeCursor[chunk];
      for (let i = 0; i < tile.vertices.length; i++, edgeSlot++) {
        if (!ownedEdges[edgeSlot]) continue;
        const a = tile.vertices[i];
        const b = tile.vertices[(i + 1) % tile.vertices.length];
        edges[edgeOffset] = a.x - origin.x;
        edges[edgeOffset + 1] = a.y - origin.y;
        edges[edgeOffset + 2] = b.x - origin.x;
        edges[edgeOffset + 3] = b.y - origin.y;
        edgeOffset += EDGE_FLOATS;
      }
      edgeCursor[chunk] = edgeOffset;
    }
  });
  for (let chunk = 0; chunk < chunkCount; chunk++) {
    const b = chunk * 4;
    if (vertexCursor[chunk] !== (chunkRanges[b] + chunkRanges[b + 1]) * VERTEX_FLOATS ||
        edgeCursor[chunk] !== (chunkRanges[b + 2] + chunkRanges[b + 3]) * EDGE_FLOATS) {
      throw new Error('GPU scene packing wrote an unexpected number of vertices.');
    }
  }

  const result = { vertices: output, triangleVertexCount, edges, edgeCount, chunkBounds, chunkRanges, origin };
  if (started !== null) performanceCapture.event('geometry-packing', {
    durationMs: performance.now() - started,
    detail: {
      thread: 'main', tiles: scene.length, bytes: packedSceneBytes(result),
      triangleVertices: result.triangleVertexCount, gridEdges: result.edgeCount, chunks: chunkCount,
      gridDedup: gridDedup ? 1 : 0,
    },
  }, performance.timeOrigin + started);
  return result;
}

export function gpuUniforms(
  options: RenderOptions, width: number, height: number, pixelRatio = 1, origin: Point = { x: 0, y: 0 },
): Float32Array {
  const theta = (options.rotation + (options.motion?.rotate ? options.motion.rotationPhase * 360 : 0)) * Math.PI / 180;
  const pan = effectivePan(options);
  const colorMode = options.motion?.colors === 'staggered' ? 2 : options.motion?.colors === 'sync' ? 1 : 0;
  const gridHsl = rgbToHsl(options.renderStyle.gridColor);
  return new Float32Array([
    width, height, pixelRatio, 0,
    pan.x + origin.x, pan.y + origin.y, 0, 0,
    Math.cos(theta), Math.sin(theta), options.zoomLevel, options.motion?.colorPhase ?? 0,
    colorMode, options.renderStyle.gridVisible ? 1 : 0, options.renderStyle.gridWidth, 0,
    gridHsl[0], gridHsl[1], gridHsl[2], 0,
  ]);
}
export { triangulatePolygon } from '@/tilings/generate/polygon';
