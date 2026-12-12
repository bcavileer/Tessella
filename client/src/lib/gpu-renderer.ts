import { positionHash, positionHashAt } from '@/lib/creative';
import { SceneGeometrySource, FlatBufferSceneGeometrySource, RenderOptions, containsGeometryBounds, effectivePan, geometryFrameBounds, sceneTileColor, sceneTileColorAt } from '@/lib/tiling-algorithms';
import { forEachGeneratorRecord } from './tilings/generator-boundary';
import { Point } from '@/types/tiling';
import { performanceCapture } from './performance-capture';
import { sampleGpuRender } from './gpu-timing';
import { gpuExperiments } from './gpu-experiments';
import { EDGE_KEY_LIMIT, EDGE_KEY_SCALE } from './gpu-edge-keys';
import { hexWindowForBounds } from './periodic-wgsl';
import type { HexWindow, PeriodicShaderAssets } from './periodic-wgsl';
import { generalPeriodicWindowForBounds } from './periodic-general-wgsl';
import type { GeneralPeriodicAssets, GeneralPeriodicWindow } from './periodic-general-wgsl';
import type { PeriodicTiling } from './tilings/generator-boundary';

const VERTEX_FLOATS = 6;
const VERTEX_BYTES = VERTEX_FLOATS * 4;
const EDGE_FLOATS = 4;
const EDGE_BYTES = EDGE_FLOATS * 4;
// Each grid edge instance expands to two triangles in the vertex shader.
const EDGE_QUAD_VERTICES = 6;
const WEBGPU_SAMPLE_COUNT = 4;

export interface GpuRenderer {
  draw(options: RenderOptions, capture?: boolean): void;
  updateScene(packed: PackedScene): void;
  subscribeFailure(listener: (message: string) => void): () => void;
  capture(): Promise<Uint8ClampedArray | null>;
  flush(): Promise<void>;
  destroy(): void;
  failure(): string | null;
}

export interface PackedScene {
  origin?: Point;
  /** Fill triangles: position.xy, hsl, colorOffset per vertex. */
  vertices: Float32Array;
  triangleVertexCount: number;
  /** Grid edges: start.xy, end.xy per instance. */
  edges: Float32Array;
  edgeCount: number;
  /** World bounds per spatial chunk: minX, minY, maxX, maxY. */
  chunkBounds: Float64Array;
  /** Per chunk: firstVertex, vertexCount, firstEdge, edgeCount. Chunks are stored in buffer order. */
  chunkRanges: Uint32Array;
}

export function packedSceneBytes(packed: PackedScene): number {
  return packed.vertices.byteLength + packed.edges.byteLength;
}

type DrawRanges = Omit<PackedScene, 'vertices' | 'edges'>;

// Renderers keep only draw ranges so uploaded vertex data can be garbage-collected.
function drawRanges(packed: PackedScene): DrawRanges {
  return {
    triangleVertexCount: packed.triangleVertexCount,
    edgeCount: packed.edgeCount,
    chunkBounds: packed.chunkBounds,
    chunkRanges: packed.chunkRanges,
    origin: packed.origin,
  };
}

export interface DrawRun {
  firstVertex: number;
  vertexCount: number;
  firstEdge: number;
  edgeCount: number;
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

export interface GpuEnvironment {
  webgl2Renderer: string | null;
  webgl2Vendor: string | null;
  webgpuVendor: string | null;
  webgpuArchitecture: string | null;
  webgpuDescription: string | null;
  webgpuFallbackAdapter: boolean | null;
  webgpuTimestampQuery: boolean;
}

function signedArea(points: Point[]): number {
  let area = 0;
  const origin = points[0];
  for (let i = 0; i < points.length; i++) {
    const a = points[i];
    const b = points[(i + 1) % points.length];
    area += (a.x - origin.x) * (b.y - origin.y) - (b.x - origin.x) * (a.y - origin.y);
  }
  return area / 2;
}

function cross(a: Point, b: Point, c: Point): number {
  return (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x);
}

function pointInTriangle(p: Point, a: Point, b: Point, c: Point, orientation: number): boolean {
  const epsilon = 1e-7;
  return orientation * cross(a, b, p) >= -epsilon &&
    orientation * cross(b, c, p) >= -epsilon &&
    orientation * cross(c, a, p) >= -epsilon;
}

export function triangulatePolygon(points: Point[]): [Point, Point, Point][] {
  if (points.length < 3) return [];
  if (points.length === 3) return [[points[0], points[1], points[2]]];

  const area = signedArea(points);
  if (Math.abs(area) < 1e-8) return [];
  const orientation = Math.sign(area);
  const remaining = points.map((_, index) => index);
  const triangles: [Point, Point, Point][] = [];

  while (remaining.length > 3) {
    let clipped = false;
    for (let i = 0; i < remaining.length; i++) {
      const previous = remaining[(i + remaining.length - 1) % remaining.length];
      const current = remaining[i];
      const next = remaining[(i + 1) % remaining.length];
      const a = points[previous];
      const b = points[current];
      const c = points[next];
      if (orientation * cross(a, b, c) <= 1e-8) continue;
      let containsPoint = false;
      for (const index of remaining) {
        if (index !== previous && index !== current && index !== next &&
            pointInTriangle(points[index], a, b, c, orientation)) {
          containsPoint = true;
          break;
        }
      }
      if (containsPoint) continue;
      triangles.push([a, b, c]);
      remaining.splice(i, 1);
      clipped = true;
      break;
    }
    if (!clipped) throw new Error('Unable to triangulate a non-convex tile.');
  }

  triangles.push([
    points[remaining[0]],
    points[remaining[1]],
    points[remaining[2]],
  ]);
  return triangles;
}

function rgbToHsl(color: string): [number, number, number] {
  const hsl = /^hsl\(([-.\d]+),\s*([.\d]+)%,\s*([.\d]+)%\)$/.exec(color);
  if (hsl) return [Number(hsl[1]) / 360, Number(hsl[2]) / 100, Number(hsl[3]) / 100];
  const [r, g, b] = [1, 3, 5].map((offset) => parseInt(color.slice(offset, offset + 2), 16) / 255);
  const max = Math.max(r, g, b);
  const min = Math.min(r, g, b);
  const delta = max - min;
  const lightness = (max + min) / 2;
  const saturation = delta === 0 ? 0 : delta / (1 - Math.abs(2 * lightness - 1));
  const hue = delta === 0 ? 0 : max === r ? (g - b) / delta / 6
    : max === g ? ((b - r) / delta + 2) / 6 : ((r - g) / delta + 4) / 6;
  return [((hue % 1) + 1) % 1, saturation, lightness];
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
  const epsilon = 1e-7;
  return orientation * flatCross(values, offset, a, b, point, centerX, centerY, factor) >= -epsilon &&
    orientation * flatCross(values, offset, b, c, point, centerX, centerY, factor) >= -epsilon &&
    orientation * flatCross(values, offset, c, a, point, centerX, centerY, factor) >= -epsilon;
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

const UNIFORM_BYTES = 80;

function hexRgb(color: string): [number, number, number] {
  return [1, 3, 5].map((offset) => parseInt(color.slice(offset, offset + 2), 16) / 255) as [number, number, number];
}

const GLSL_UNIFORMS = `
uniform vec4 view;
uniform vec4 camera;
uniform vec4 transformData;
uniform vec4 modes;
uniform vec4 gridColor;
vec4 clipPosition(vec2 worldPosition) {
  vec2 local = (worldPosition + camera.xy - view.xy * 0.5) * transformData.z;
  vec2 rotated = vec2(
    local.x * transformData.x - local.y * transformData.y,
    local.x * transformData.y + local.y * transformData.x
  );
  vec2 screen = rotated + view.xy * 0.5;
  return vec4(screen.x / view.x * 2.0 - 1.0, 1.0 - screen.y / view.y * 2.0, 0.0, 1.0);
}
`;

const WEBGL_VERTEX = `#version 300 es
layout(location=0) in vec2 position;
layout(location=1) in vec3 hsl;
layout(location=2) in float colorOffset;
${GLSL_UNIFORMS}
out vec3 tileHsl;
out float tileOffset;
void main() {
  gl_Position = clipPosition(position);
  tileHsl = hsl;
  tileOffset = colorOffset;
}`;

// Corners reproduce the former per-vertex quad: (a,+) (b,+) (b,-) (a,+) (b,-) (a,-).
const WEBGL_LINE_VERTEX = `#version 300 es
layout(location=0) in vec4 edge;
${GLSL_UNIFORMS}
out float lineSide;
void main() {
  int corner = gl_VertexID;
  bool useEnd = corner == 1 || corner == 2 || corner == 4;
  float side = (corner == 0 || corner == 1 || corner == 3) ? 1.0 : -1.0;
  vec2 delta = edge.zw - edge.xy;
  float edgeLength = length(delta);
  vec2 normal = edgeLength > 0.0 ? vec2(-delta.y, delta.x) / edgeLength : vec2(0.0);
  vec2 worldPosition = (useEnd ? edge.zw : edge.xy)
    + normal * side * ((modes.z * 0.5 + 1.0 / view.z) / transformData.z);
  gl_Position = clipPosition(worldPosition);
  lineSide = side;
}`;

const COLOR_FUNCTION_GLSL = `
vec3 hslToRgb(vec3 hsl) {
  float h = fract(hsl.x);
  float saturation = hsl.y;
  float lightness = hsl.z;
  float chroma = (1.0 - abs(2.0 * lightness - 1.0)) * saturation;
  float x = chroma * (1.0 - abs(mod(h * 6.0, 2.0) - 1.0));
  vec3 rgb;
  if (h * 6.0 < 1.0) rgb = vec3(chroma, x, 0.0);
  else if (h * 6.0 < 2.0) rgb = vec3(x, chroma, 0.0);
  else if (h * 6.0 < 3.0) rgb = vec3(0.0, chroma, x);
  else if (h * 6.0 < 4.0) rgb = vec3(0.0, x, chroma);
  else if (h * 6.0 < 5.0) rgb = vec3(x, 0.0, chroma);
  else rgb = vec3(chroma, 0.0, x);
  return rgb + vec3(lightness - chroma * 0.5);
}
`;

const WEBGL_FRAGMENT = `#version 300 es
precision highp float;
in vec3 tileHsl;
in float tileOffset;
uniform vec4 transformData;
uniform vec4 modes;
out vec4 outputColor;
${COLOR_FUNCTION_GLSL}
void main() {
  float hue = tileHsl.x;
  if (modes.x > 0.5) {
    hue = fract(hue + transformData.w + (modes.x > 1.5 ? tileOffset : 0.0));
  }
  float lightness = tileHsl.z;
  if (modes.x > 0.5 && tileHsl.y == 0.0) {
    lightness = clamp(lightness + 0.2 * sin(hue * 6.283185307), 0.0, 1.0);
  }
  outputColor = vec4(hslToRgb(vec3(hue, tileHsl.y, lightness)), 1.0);
}`;

const WEBGL_LINE_FRAGMENT = `#version 300 es
precision highp float;
in float lineSide;
uniform vec4 modes;
uniform vec4 view;
uniform vec4 gridColor;
out vec4 outputColor;
${COLOR_FUNCTION_GLSL}
void main() {
  float lineDistance = lineSide * (modes.z * 0.5 + 1.0 / view.z);
  float pixelWidth = max(fwidth(lineDistance), 0.00001);
  float coverage = clamp((modes.z * 0.5 - lineDistance) / pixelWidth + 0.5, 0.0, 1.0)
    - clamp((-modes.z * 0.5 - lineDistance) / pixelWidth + 0.5, 0.0, 1.0);
  // Each shared edge is drawn once; match the coverage of the two overlapping strokes Canvas draws.
  outputColor = vec4(hslToRgb(gridColor.xyz), coverage * (2.0 - coverage));
}`;

function compileShader(gl: WebGL2RenderingContext, type: number, source: string): WebGLShader {
  const shader = gl.createShader(type);
  if (!shader) throw new Error('Unable to allocate a WebGL shader.');
  gl.shaderSource(shader, source);
  gl.compileShader(shader);
  if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) {
    const message = gl.getShaderInfoLog(shader) ?? 'Unknown shader compilation error';
    gl.deleteShader(shader);
    throw new Error(message);
  }
  return shader;
}

function linkProgram(gl: WebGL2RenderingContext, vertexSource: string, fragmentSource: string): WebGLProgram {
  const vertexShader = compileShader(gl, gl.VERTEX_SHADER, vertexSource);
  const fragmentShader = compileShader(gl, gl.FRAGMENT_SHADER, fragmentSource);
  const program = gl.createProgram();
  if (!program) throw new Error('Unable to allocate a WebGL program.');
  gl.attachShader(program, vertexShader);
  gl.attachShader(program, fragmentShader);
  gl.linkProgram(program);
  gl.deleteShader(vertexShader);
  gl.deleteShader(fragmentShader);
  if (!gl.getProgramParameter(program, gl.LINK_STATUS)) {
    const message = gl.getProgramInfoLog(program) ?? 'Unknown WebGL link error';
    gl.deleteProgram(program);
    throw new Error(message);
  }
  return program;
}

type UniformLocations = (WebGLUniformLocation | null)[];

const UNIFORM_NAMES = ['view', 'camera', 'transformData', 'modes', 'gridColor'];

function uniformLocationsFor(gl: WebGL2RenderingContext, program: WebGLProgram): UniformLocations {
  return UNIFORM_NAMES.map((name) => gl.getUniformLocation(program, name));
}

// Unused uniforms resolve to null locations, which WebGL ignores.
function setUniforms(gl: WebGL2RenderingContext, locations: UniformLocations, values: Float32Array): void {
  locations.forEach((location, index) => gl.uniform4fv(location, values.subarray(index * 4, index * 4 + 4)));
}

export function createWebGl2Renderer(
  canvas: HTMLCanvasElement,
  packed: PackedScene,
  width: number,
  height: number,
  environment?: Partial<GpuEnvironment>,
): GpuRenderer & { environment: Partial<GpuEnvironment> } {
  const gl = canvas.getContext('webgl2', { antialias: true, preserveDrawingBuffer: true });
  if (!gl) throw new Error('WebGL2 is unavailable.');
  const debug = gl.getExtension('WEBGL_debug_renderer_info');
  const activeEnvironment: Partial<GpuEnvironment> = {
    ...environment,
    webgl2Renderer: debug
      ? String(gl.getParameter(debug.UNMASKED_RENDERER_WEBGL))
      : String(gl.getParameter(gl.RENDERER)),
    webgl2Vendor: debug
      ? String(gl.getParameter(debug.UNMASKED_VENDOR_WEBGL))
      : String(gl.getParameter(gl.VENDOR)),
  };
  const program = linkProgram(gl, WEBGL_VERTEX, WEBGL_FRAGMENT);
  const lineProgram = linkProgram(gl, WEBGL_LINE_VERTEX, WEBGL_LINE_FRAGMENT);

  const vertexArray = gl.createVertexArray();
  const vertexBuffer = gl.createBuffer();
  const lineVertexArray = gl.createVertexArray();
  const edgeBuffer = gl.createBuffer();
  if (!vertexArray || !vertexBuffer || !lineVertexArray || !edgeBuffer) {
    throw new Error('Unable to allocate WebGL geometry buffers.');
  }
  const upload = (scene: PackedScene, initial: boolean) => {
    const uploadStart = performanceCapture.isRecording() ? performance.now() : null;
    gl.bindBuffer(gl.ARRAY_BUFFER, vertexBuffer);
    gl.bufferData(gl.ARRAY_BUFFER, scene.vertices, gl.STATIC_DRAW);
    gl.bindBuffer(gl.ARRAY_BUFFER, edgeBuffer);
    gl.bufferData(gl.ARRAY_BUFFER, scene.edges, gl.STATIC_DRAW);
    gl.bindBuffer(gl.ARRAY_BUFFER, null);
    if (uploadStart !== null) performanceCapture.event('upload-submission', {
      durationMs: performance.now() - uploadStart,
      detail: { renderer: 'webgl2', bytes: packedSceneBytes(scene), initial },
    }, performance.timeOrigin + uploadStart);
  };
  upload(packed, true);
  gl.bindVertexArray(vertexArray);
  gl.bindBuffer(gl.ARRAY_BUFFER, vertexBuffer);
  gl.enableVertexAttribArray(0);
  gl.vertexAttribPointer(0, 2, gl.FLOAT, false, VERTEX_BYTES, 0);
  gl.enableVertexAttribArray(1);
  gl.vertexAttribPointer(1, 3, gl.FLOAT, false, VERTEX_BYTES, 8);
  gl.enableVertexAttribArray(2);
  gl.vertexAttribPointer(2, 1, gl.FLOAT, false, VERTEX_BYTES, 20);
  gl.bindVertexArray(lineVertexArray);
  gl.bindBuffer(gl.ARRAY_BUFFER, edgeBuffer);
  gl.enableVertexAttribArray(0);
  gl.vertexAttribPointer(0, 4, gl.FLOAT, false, EDGE_BYTES, 0);
  gl.vertexAttribDivisor(0, 1);
  gl.bindVertexArray(null);
  gl.bindBuffer(gl.ARRAY_BUFFER, null);

  const fillUniforms = uniformLocationsFor(gl, program);
  const lineUniforms = uniformLocationsFor(gl, lineProgram);
  gl.viewport(0, 0, canvas.width, canvas.height);
  gl.enable(gl.BLEND);
  gl.blendFuncSeparate(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA, gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
  let capturedPixels: Uint8ClampedArray | null = null;
  let geometry = drawRanges(packed);
  let destroyed = false;
  let failureMessage: string | null = null;
  const failureListeners = new Set<(message: string) => void>();
  const handleContextLost = (event: Event) => {
    event.preventDefault();
    failureMessage = 'The WebGL2 context was lost.';
    failureListeners.forEach((listener) => listener(failureMessage!));
  };
  canvas.addEventListener('webglcontextlost', handleContextLost);

  return {
    environment: activeEnvironment,
    draw(options, capture = false) {
      if (destroyed) throw new Error('The WebGL2 renderer has been destroyed.');
      const uniforms = gpuUniforms(options, width, height, Math.min(canvas.width / width, canvas.height / height), geometry.origin);
      gl.viewport(0, 0, canvas.width, canvas.height);
      gl.clearColor(...hexRgb(options.renderStyle.groutColor), 1);
      gl.clear(gl.COLOR_BUFFER_BIT);
      gl.useProgram(program);
      setUniforms(gl, fillUniforms, uniforms);
      const runs = visibleDrawRuns(geometry, options, width, height);
      gl.bindVertexArray(vertexArray);
      for (const run of runs) {
        if (run.vertexCount) gl.drawArrays(gl.TRIANGLES, run.firstVertex, run.vertexCount);
      }
      if (options.renderStyle.gridVisible && geometry.edgeCount) {
        gl.useProgram(lineProgram);
        setUniforms(gl, lineUniforms, uniforms);
        gl.bindVertexArray(lineVertexArray);
        gl.bindBuffer(gl.ARRAY_BUFFER, edgeBuffer);
        // WebGL2 has no base instance, so each run re-points the instanced attribute.
        for (const run of runs) {
          if (!run.edgeCount) continue;
          gl.vertexAttribPointer(0, 4, gl.FLOAT, false, EDGE_BYTES, run.firstEdge * EDGE_BYTES);
          gl.drawArraysInstanced(gl.TRIANGLES, 0, EDGE_QUAD_VERTICES, run.edgeCount);
        }
        gl.bindBuffer(gl.ARRAY_BUFFER, null);
      }
      gl.bindVertexArray(null);
      if (capture) {
        // Read the physical backing store, which differs from the CSS size at fractional scales.
        const width = canvas.width;
        const height = canvas.height;
        const source = new Uint8Array(width * height * 4);
        gl.readPixels(0, 0, width, height, gl.RGBA, gl.UNSIGNED_BYTE, source);
        capturedPixels = new Uint8ClampedArray(source);
        const rowBytes = width * 4;
        for (let y = 0; y < Math.floor(height / 2); y++) {
          const other = height - y - 1;
          for (let x = 0; x < rowBytes; x++) {
            const a = y * rowBytes + x;
            const b = other * rowBytes + x;
            const value = capturedPixels[a];
            capturedPixels[a] = capturedPixels[b];
            capturedPixels[b] = value;
          }
        }
      }
    },
    updateScene(next) {
      if (destroyed) throw new Error('The WebGL2 renderer has been destroyed.');
      upload(next, false);
      geometry = drawRanges(next);
    },
    subscribeFailure(listener) {
      failureListeners.add(listener);
      return () => failureListeners.delete(listener);
    },
    async capture() {
      return capturedPixels;
    },
    async flush() {
      gl.finish();
    },
    destroy() {
      if (destroyed) return;
      destroyed = true;
      canvas.removeEventListener('webglcontextlost', handleContextLost);
      failureListeners.clear();
      gl.deleteBuffer(vertexBuffer);
      gl.deleteBuffer(edgeBuffer);
      gl.deleteVertexArray(vertexArray);
      gl.deleteVertexArray(lineVertexArray);
      gl.deleteProgram(program);
      gl.deleteProgram(lineProgram);
    },
    failure() {
      return failureMessage ?? (gl.isContextLost() ? 'The WebGL2 context was lost.' : null);
    },
  };
}

const WGSL = `
struct Uniforms {
  view: vec4f,
  camera: vec4f,
  transform: vec4f,
  modes: vec4f,
  gridColor: vec4f,
};
struct VertexInput {
  @location(0) position: vec2f,
  @location(1) hsl: vec3f,
  @location(2) colorOffset: f32,
};
struct VertexOutput {
  @builtin(position) position: vec4f,
  @location(0) hsl: vec3f,
  @location(1) colorOffset: f32,
};
struct LineOutput {
  @builtin(position) position: vec4f,
  @location(0) side: f32,
};
@group(0) @binding(0) var<uniform> uniforms: Uniforms;
fn clipPosition(worldPosition: vec2f) -> vec4f {
  let local = (worldPosition + uniforms.camera.xy - uniforms.view.xy * 0.5) * uniforms.transform.z;
  let rotated = vec2f(
    local.x * uniforms.transform.x - local.y * uniforms.transform.y,
    local.x * uniforms.transform.y + local.y * uniforms.transform.x
  );
  let screen = rotated + uniforms.view.xy * 0.5;
  return vec4f(
    screen.x / uniforms.view.x * 2.0 - 1.0,
    1.0 - screen.y / uniforms.view.y * 2.0,
    0.0,
    1.0
  );
}
@vertex fn vertexMain(input: VertexInput) -> VertexOutput {
  var output: VertexOutput;
  output.position = clipPosition(input.position);
  output.hsl = input.hsl;
  output.colorOffset = input.colorOffset;
  return output;
}
// Corners reproduce the former per-vertex quad: (a,+) (b,+) (b,-) (a,+) (b,-) (a,-).
@vertex fn lineVertexMain(@builtin(vertex_index) corner: u32, @location(0) edge: vec4f) -> LineOutput {
  let useEnd = corner == 1u || corner == 2u || corner == 4u;
  let side = select(-1.0, 1.0, corner == 0u || corner == 1u || corner == 3u);
  let delta = edge.zw - edge.xy;
  let edgeLength = length(delta);
  var normal = vec2f(0.0);
  if (edgeLength > 0.0) {
    normal = vec2f(-delta.y, delta.x) / edgeLength;
  }
  let worldPosition = select(edge.xy, edge.zw, useEnd)
    + normal * side * ((uniforms.modes.z * 0.5 + 1.0 / uniforms.view.z) / uniforms.transform.z);
  var output: LineOutput;
  output.position = clipPosition(worldPosition);
  output.side = side;
  return output;
}
fn hslToRgb(hsl: vec3f) -> vec3f {
  let hue = fract(hsl.x);
  let chroma = (1.0 - abs(2.0 * hsl.z - 1.0)) * hsl.y;
  let x = chroma * (1.0 - abs(hue * 6.0 % 2.0 - 1.0));
  var rgb: vec3f;
  if (hue * 6.0 < 1.0) {
    rgb = vec3f(chroma, x, 0.0);
  } else if (hue * 6.0 < 2.0) {
    rgb = vec3f(x, chroma, 0.0);
  } else if (hue * 6.0 < 3.0) {
    rgb = vec3f(0.0, chroma, x);
  } else if (hue * 6.0 < 4.0) {
    rgb = vec3f(0.0, x, chroma);
  } else if (hue * 6.0 < 5.0) {
    rgb = vec3f(x, 0.0, chroma);
  } else {
    rgb = vec3f(chroma, 0.0, x);
  }
  return rgb + vec3f(hsl.z - chroma * 0.5);
}
@fragment fn lineFragmentMain(input: LineOutput) -> @location(0) vec4f {
  let lineDistance = input.side * (uniforms.modes.z * 0.5 + 1.0 / uniforms.view.z);
  let pixelWidth = max(fwidth(lineDistance), 0.00001);
  let coverage = clamp((uniforms.modes.z * 0.5 - lineDistance) / pixelWidth + 0.5, 0.0, 1.0)
    - clamp((-uniforms.modes.z * 0.5 - lineDistance) / pixelWidth + 0.5, 0.0, 1.0);
  // Each shared edge is drawn once; match the coverage of the two overlapping strokes Canvas draws.
  return vec4f(hslToRgb(uniforms.gridColor.xyz), coverage * (2.0 - coverage));
}
@fragment fn fragmentMain(input: VertexOutput) -> @location(0) vec4f {
  var hue = input.hsl.x;
  if (uniforms.modes.x > 0.5) {
    let stagger = select(0.0, input.colorOffset, uniforms.modes.x > 1.5);
    hue = fract(hue + uniforms.transform.w + stagger);
  }
  var lightness = input.hsl.z;
  if (uniforms.modes.x > 0.5 && input.hsl.y == 0.0) {
    lightness = clamp(lightness + 0.2 * sin(hue * 6.283185307), 0.0, 1.0);
  }
  return vec4f(hslToRgb(vec3f(hue, input.hsl.y, lightness)), 1.0);
}
`;

const PERIODIC_ENTRY_POINTS = `
struct HexData {
  window: vec4i,
  parameters: vec4f,
  color: vec4f,
};
@group(0) @binding(1) var<uniform> hex: HexData;
fn hexIndex(instance: u32) -> vec2i {
  let countJ = u32(hex.window.z);
  return vec2i(hex.window.x + i32(instance / countJ), hex.window.y + i32(instance % countJ));
}
fn hexVertex(cell: vec2i, vertex: u32) -> vec2f {
  if (hex.parameters.z > 0.5) {
    return hex_pointy_vertex(cell.x, cell.y, vertex, hex.parameters.x);
  }
  return hex_flat_vertex(cell.x, cell.y, vertex, hex.parameters.x);
}
@vertex fn hexFill(@builtin(vertex_index) vertex: u32, @builtin(instance_index) instance: u32) -> VertexOutput {
  let cell = hexIndex(instance);
  let center = (hexVertex(cell, 0u) + hexVertex(cell, 3u)) * 0.5;
  let edge = vertex / 3u;
  let corner = vertex % 3u;
  var position = center;
  if (corner != 0u) {
    let original = hexVertex(cell, (edge + corner - 1u) % 6u);
    position = center + (original - center) * hex.parameters.y;
  }
  var output: VertexOutput;
  output.position = clipPosition(position);
  output.hsl = hex.color.xyz;
  output.colorOffset = 0.0;
  return output;
}
@vertex fn hexLine(@builtin(vertex_index) corner: u32, @builtin(instance_index) instance: u32) -> LineOutput {
  let cell = hexIndex(instance / 3u);
  let edge = instance % 3u;
  let a = hexVertex(cell, edge);
  let b = hexVertex(cell, edge + 1u);
  let useEnd = corner == 1u || corner == 2u || corner == 4u;
  let side = select(-1.0, 1.0, corner == 0u || corner == 1u || corner == 3u);
  let delta = b - a;
  let edgeLength = length(delta);
  var normal = vec2f(0.0);
  if (edgeLength > 0.0) { normal = vec2f(-delta.y, delta.x) / edgeLength; }
  let worldPosition = select(a, b, useEnd)
    + normal * side * ((uniforms.modes.z * 0.5 + 1.0 / uniforms.view.z) / uniforms.transform.z);
  var output: LineOutput;
  output.position = clipPosition(worldPosition);
  output.side = side;
  return output;
}
`;

const GENERAL_PERIODIC_ENTRY_POINTS = `
struct PeriodicData {
  window: vec4i,
  frame: vec4f,
  parameters: vec4f,
  color0: vec4f,
  color1: vec4f,
  color2: vec4f,
};
@group(0) @binding(1) var<uniform> periodic: PeriodicData;
fn periodicCell(instance: u32) -> vec2i {
  let countJ = u32(periodic.window.z);
  return vec2i(periodic.window.x + i32(instance / countJ), periodic.window.y + i32(instance % countJ));
}
fn periodicPoint(cell: vec2i, tile: u32, vertex: u32) -> vec2f {
  let p = periodic_vertex(cell.x, cell.y, tile, vertex, periodic.parameters.y);
  return vec2f(periodic.frame.x * p.x + periodic.frame.y * p.y,
    periodic.frame.z * p.x + periodic.frame.w * p.y);
}
fn periodicCenter(cell: vec2i, tile: u32, count: u32) -> vec2f {
  var center = vec2f(0.0);
  for (var index = 0u; index < count; index++) {
    center += periodicPoint(cell, tile, index);
  }
  return center / f32(count);
}
@vertex fn periodicFill(@builtin(vertex_index) vertex: u32, @builtin(instance_index) instance: u32) -> VertexOutput {
  let tileCount = u32(periodic.window.w);
  let tile = instance % tileCount;
  let cell = periodicCell(instance / tileCount);
  let info = periodic_tile_info(tile);
  let center = periodicCenter(cell, tile, info.x);
  let edge = vertex / 3u;
  let corner = vertex % 3u;
  var position = center;
  if (edge < info.x && corner != 0u) {
    let original = periodicPoint(cell, tile, (edge + corner - 1u) % info.x);
    position = center + (original - center) * periodic.parameters.x;
  }
  var color = periodic.color0.xyz;
  if (info.y == 1u) { color = periodic.color1.xyz; }
  if (info.y == 2u) { color = periodic.color2.xyz; }
  var output: VertexOutput;
  output.position = clipPosition(position);
  output.hsl = color;
  output.colorOffset = 0.0;
  return output;
}
@vertex fn periodicLine(@builtin(vertex_index) corner: u32, @builtin(instance_index) instance: u32) -> LineOutput {
  let edgeCount = u32(periodic.parameters.z);
  let cell = periodicCell(instance / edgeCount);
  let owned = periodic_owned_edge(instance % edgeCount);
  let count = periodic_tile_info(owned.x).x;
  let a = periodicPoint(cell, owned.x, owned.y);
  let b = periodicPoint(cell, owned.x, (owned.y + 1u) % count);
  let useEnd = corner == 1u || corner == 2u || corner == 4u;
  let side = select(-1.0, 1.0, corner == 0u || corner == 1u || corner == 3u);
  let delta = b - a;
  let edgeLength = length(delta);
  var normal = vec2f(0.0);
  if (edgeLength > 0.0) { normal = vec2f(-delta.y, delta.x) / edgeLength; }
  let position = select(a, b, useEnd)
    + normal * side * ((uniforms.modes.z * 0.5 + 1.0 / uniforms.view.z) / uniforms.transform.z);
  var output: LineOutput;
  output.position = clipPosition(position);
  output.side = side;
  return output;
}
`;

function prepareWebGpuCapture(
  device: GPUDevice, encoder: GPUCommandEncoder, texture: GPUTexture,
  format: GPUTextureFormat, width: number, height: number,
): () => Promise<Uint8ClampedArray> {
  const bytesPerRow = Math.ceil((width * 4) / 256) * 256;
  const readback = device.createBuffer({
    size: bytesPerRow * height, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ,
  });
  encoder.copyTextureToBuffer({ texture }, { buffer: readback, bytesPerRow }, { width, height });
  return async () => {
    let mappedBuffer = false;
    try {
      await readback.mapAsync(GPUMapMode.READ);
      mappedBuffer = true;
      const mapped = new Uint8Array(readback.getMappedRange());
      const result = new Uint8ClampedArray(width * height * 4);
      for (let y = 0; y < height; y++) {
        for (let x = 0; x < width; x++) {
          const source = y * bytesPerRow + x * 4;
          const target = (y * width + x) * 4;
          if (format === 'bgra8unorm') {
            result[target] = mapped[source + 2];
            result[target + 1] = mapped[source + 1];
            result[target + 2] = mapped[source];
            result[target + 3] = mapped[source + 3];
          } else {
            result.set(mapped.subarray(source, source + 4), target);
          }
        }
      }
      return result;
    } finally {
      if (mappedBuffer) readback.unmap();
      readback.destroy();
    }
  };
}

function vertexBufferWithinLimit(device: GPUDevice, bytes: number): void {
  const limit = device.limits?.maxBufferSize;
  if (limit && bytes > limit) {
    const mib = (value: number) => (value / 2 ** 20).toFixed(1);
    throw new Error(`Scene too large for WebGPU: ${mib(bytes)} MiB of geometry exceeds the ${mib(limit)} MiB buffer limit.`);
  }
}

let sharedWebGpuAdapter: Promise<GPUAdapter> | null = null;
let sharedWebGpu: Promise<{ adapter: GPUAdapter; device: GPUDevice }> | null = null;
interface WebGpuPipelines {
  fill: GPURenderPipeline;
  line: GPURenderPipeline;
}
const sharedWebGpuPipelines = new WeakMap<
  GPUDevice,
  Map<GPUTextureFormat, Promise<WebGpuPipelines>>
>();
const sharedWebGpuFailureListeners = new WeakMap<
  GPUDevice,
  Set<(message: string) => void>
>();

async function sharedWebGpuDevice(
  allowFallbackAdapter = true,
): Promise<{ adapter: GPUAdapter; device: GPUDevice }> {
  if (!sharedWebGpuAdapter) {
    sharedWebGpuAdapter = (async () => {
      if (!navigator.gpu) throw new Error('WebGPU is unavailable.');
      const adapter = await navigator.gpu.requestAdapter({ powerPreference: 'high-performance' });
      if (!adapter) throw new Error('No WebGPU adapter is available.');
      return adapter;
    })().catch((error) => {
      sharedWebGpuAdapter = null;
      throw error;
    });
  }
  const adapter = await sharedWebGpuAdapter;
  if (!allowFallbackAdapter && adapter.info.isFallbackAdapter) {
    throw new Error('WebGPU selected a software fallback adapter for interactive rendering.');
  }
  if (!sharedWebGpu) {
    sharedWebGpu = (async () => {
      const requiredFeatures: GPUFeatureName[] =
        adapter.features.has('timestamp-query') ? ['timestamp-query'] : [];
      // The default 256 MiB buffer limit is below large animated scenes on many GPUs.
      const maxBufferSize = adapter.limits?.maxBufferSize;
      const device = await adapter.requestDevice({
        requiredFeatures,
        ...(maxBufferSize ? { requiredLimits: { maxBufferSize } } : {}),
      });
      device.lost.then(() => {
        sharedWebGpu = null;
        // A lost device can invalidate its adapter; request a fresh one next time.
        sharedWebGpuAdapter = null;
      });
      return { adapter, device };
    })().catch((error) => {
      sharedWebGpu = null;
      throw error;
    });
  }
  return sharedWebGpu;
}

function sharedWebGpuPipeline(
  device: GPUDevice,
  format: GPUTextureFormat,
): Promise<WebGpuPipelines> {
  let pipelines = sharedWebGpuPipelines.get(device);
  if (!pipelines) {
    pipelines = new Map();
    sharedWebGpuPipelines.set(device, pipelines);
  }
  const existing = pipelines.get(format);
  if (existing) return existing;

  const promise = (async () => {
    const module = device.createShaderModule({ code: WGSL });
    const compilation = await module.getCompilationInfo();
    const errors = compilation.messages.filter((message) => message.type === 'error');
    if (errors.length) throw new Error(errors.map((message) => message.message).join('\n'));

    const vertexLayout: GPUVertexBufferLayout = {
      arrayStride: VERTEX_BYTES,
      attributes: [
        { shaderLocation: 0, offset: 0, format: 'float32x2' },
        { shaderLocation: 1, offset: 8, format: 'float32x3' },
        { shaderLocation: 2, offset: 20, format: 'float32' },
      ] as GPUVertexAttribute[],
    };
    const edgeLayout: GPUVertexBufferLayout = {
      arrayStride: EDGE_BYTES,
      stepMode: 'instance',
      attributes: [{ shaderLocation: 0, offset: 0, format: 'float32x4' }] as GPUVertexAttribute[],
    };
    const colorTarget: GPUColorTargetState = {
      format,
      blend: {
        color: { srcFactor: 'src-alpha', dstFactor: 'one-minus-src-alpha' },
        alpha: { srcFactor: 'one', dstFactor: 'one-minus-src-alpha' },
      },
    };
    const [fill, line] = await Promise.all([
      device.createRenderPipelineAsync({
        layout: 'auto',
        vertex: { module, entryPoint: 'vertexMain', buffers: [vertexLayout] },
        fragment: { module, entryPoint: 'fragmentMain', targets: [colorTarget] },
        primitive: { topology: 'triangle-list' },
        multisample: { count: WEBGPU_SAMPLE_COUNT },
      }),
      device.createRenderPipelineAsync({
        layout: 'auto',
        vertex: { module, entryPoint: 'lineVertexMain', buffers: [edgeLayout] },
        fragment: { module, entryPoint: 'lineFragmentMain', targets: [colorTarget] },
        primitive: { topology: 'triangle-list' },
        multisample: { count: WEBGPU_SAMPLE_COUNT },
      }),
    ]);
    return { fill, line };
  })().catch((error) => {
    pipelines?.delete(format);
    throw error;
  });
  pipelines.set(format, promise);
  return promise;
}

export async function warmWebGpuRenderer(allowFallbackAdapter = true): Promise<void> {
  const { device } = await sharedWebGpuDevice(allowFallbackAdapter);
  await sharedWebGpuPipeline(device, navigator.gpu.getPreferredCanvasFormat());
}

export function subscribeToWebGpuFailures(
  device: GPUDevice,
  listener: (message: string) => void,
): () => void {
  let listeners = sharedWebGpuFailureListeners.get(device);
  if (!listeners) {
    listeners = new Set();
    sharedWebGpuFailureListeners.set(device, listeners);
    device.lost.then((info) => {
      if (info.reason === 'destroyed') return;
      const message = `WebGPU device lost: ${info.message || info.reason}`;
      listeners?.forEach((subscriber) => subscriber(message));
    });
    device.addEventListener('uncapturederror', (event) => {
      const message = `WebGPU error: ${event.error.message}`;
      listeners?.forEach((subscriber) => subscriber(message));
    });
  }
  listeners.add(listener);
  return () => listeners?.delete(listener);
}

export async function createWebGpuRenderer(
  canvas: HTMLCanvasElement,
  packed: PackedScene,
  width: number,
  height: number,
  diagnostics: string[],
  allowFallbackAdapter = true,
  allowCapture = false,
): Promise<GpuRenderer & { environment: Partial<GpuEnvironment> }> {
  const { adapter, device } = await sharedWebGpuDevice(allowFallbackAdapter);
  const features = adapter.features.has('timestamp-query');
  const info = adapter.info;
  const environment: Partial<GpuEnvironment> = {
    webgpuVendor: info.vendor,
    webgpuArchitecture: info.architecture,
    webgpuDescription: info.description,
    webgpuFallbackAdapter: info.isFallbackAdapter,
    webgpuTimestampQuery: features,
  };
  const context = canvas.getContext('webgpu');
  if (!context) throw new Error('Unable to create a WebGPU canvas context.');
  const format = navigator.gpu.getPreferredCanvasFormat();
  // Hardware swap-chain textures reject copyTextureToBuffer unless COPY_SRC is requested.
  context.configure({
    device,
    format,
    alphaMode: 'opaque',
    usage: allowCapture
      ? GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC
      : GPUTextureUsage.RENDER_ATTACHMENT,
  });
  const pipelines = await sharedWebGpuPipeline(device, format);
  // Vertex buffers grow but never shrink; zero-sized scenes still get a valid buffer.
  const createGeometryBuffer = (bytes: number) => {
    vertexBufferWithinLimit(device, bytes);
    return device.createBuffer({
      size: Math.max(bytes, 4),
      usage: GPUBufferUsage.VERTEX | GPUBufferUsage.COPY_DST,
    });
  };
  const retire = (buffer: GPUBuffer) => {
    void device.queue.onSubmittedWorkDone().then(() => buffer.destroy(), () => buffer.destroy());
  };
  let vertexBuffer = createGeometryBuffer(packed.vertices.byteLength);
  let edgeBuffer = createGeometryBuffer(packed.edges.byteLength);
  const upload = (scene: PackedScene, initial: boolean) => {
    if (scene.vertices.byteLength > vertexBuffer.size) {
      const next = createGeometryBuffer(scene.vertices.byteLength);
      retire(vertexBuffer);
      vertexBuffer = next;
    }
    if (scene.edges.byteLength > edgeBuffer.size) {
      const next = createGeometryBuffer(scene.edges.byteLength);
      retire(edgeBuffer);
      edgeBuffer = next;
    }
    const uploadStart = performanceCapture.isRecording() ? performance.now() : null;
    device.queue.writeBuffer(vertexBuffer, 0, scene.vertices);
    device.queue.writeBuffer(edgeBuffer, 0, scene.edges);
    if (uploadStart !== null) performanceCapture.event('upload-submission', {
      durationMs: performance.now() - uploadStart,
      detail: { renderer: 'webgpu', bytes: packedSceneBytes(scene), initial },
    }, performance.timeOrigin + uploadStart);
  };
  upload(packed, true);
  const uniformBuffer = device.createBuffer({
    size: UNIFORM_BYTES,
    usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST,
  });
  // 'auto' layouts are pipeline-specific, so each pipeline gets its own bind group.
  const bindGroupFor = (pipeline: GPURenderPipeline) => device.createBindGroup({
    layout: pipeline.getBindGroupLayout(0),
    entries: [{ binding: 0, resource: { buffer: uniformBuffer } }],
  });
  const fillBindGroup = bindGroupFor(pipelines.fill);
  const lineBindGroup = bindGroupFor(pipelines.line);
  let multisampleTexture: GPUTexture | null = null;
  let capturePromise: Promise<Uint8ClampedArray> | null = null;
  let destroyed = false;
  let geometry = drawRanges(packed);
  let failureMessage: string | null = null;
  const failureListeners = new Set<(message: string) => void>();
  const unsubscribeFailures = subscribeToWebGpuFailures(device, (message) => {
    if (destroyed) return;
    failureMessage = message;
    diagnostics.push(message);
    failureListeners.forEach((listener) => listener(message));
  });

  return {
    environment,
    draw(options, capture = false) {
      if (destroyed) throw new Error('The WebGPU renderer has been destroyed.');
      device.queue.writeBuffer(uniformBuffer, 0, gpuUniforms(
        options, width, height, Math.min(canvas.width / width, canvas.height / height), geometry.origin,
      ));
      const encoder = device.createCommandEncoder();
      const currentTexture = context.getCurrentTexture();
      if (!multisampleTexture ||
          multisampleTexture.width !== currentTexture.width ||
          multisampleTexture.height !== currentTexture.height) {
        multisampleTexture?.destroy();
        multisampleTexture = device.createTexture({
          size: { width: currentTexture.width, height: currentTexture.height },
          format,
          sampleCount: WEBGPU_SAMPLE_COUNT,
          usage: GPUTextureUsage.RENDER_ATTACHMENT,
        });
      }
      const grout = hexRgb(options.renderStyle.groutColor);
      const msaaView = multisampleTexture.createView();
      const clearValue = { r: grout[0], g: grout[1], b: grout[2], a: 1 };
      const drawLines = options.renderStyle.gridVisible && geometry.edgeCount > 0;
      const runs = visibleDrawRuns(geometry, options, width, height);
      const timing = sampleGpuRender(device, 'standard-render', drawLines ? ['fill', 'lines'] : ['fill'], {
        drawnTriangleVertices: runs.reduce((sum, run) => sum + run.vertexCount, 0),
        drawnEdges: drawLines ? runs.reduce((sum, run) => sum + run.edgeCount, 0) : 0,
        drawRuns: runs.length,
      });
      try {
        // Sampled frames split fill and lines into two timed passes; the multisample
        // contents are stored between them so the resolved image is unchanged.
        const split = timing !== null && drawLines;
        const fillAttachment: GPURenderPassColorAttachment = split
          ? { view: msaaView, clearValue, loadOp: 'clear', storeOp: 'store' }
          : { view: msaaView, resolveTarget: currentTexture.createView(), clearValue, loadOp: 'clear', storeOp: 'discard' };
        let pass = encoder.beginRenderPass({
          colorAttachments: [fillAttachment],
          ...(timing ? { timestampWrites: timing.passWrites(0) } : {}),
        });
        pass.setPipeline(pipelines.fill);
        pass.setBindGroup(0, fillBindGroup);
        pass.setVertexBuffer(0, vertexBuffer);
        for (const run of runs) {
          if (run.vertexCount) pass.draw(run.vertexCount, 1, run.firstVertex);
        }
        if (split && timing) {
          pass.end();
          pass = encoder.beginRenderPass({
            colorAttachments: [{
              view: msaaView, resolveTarget: currentTexture.createView(), loadOp: 'load', storeOp: 'discard',
            } satisfies GPURenderPassColorAttachment],
            timestampWrites: timing.passWrites(1),
          });
        }
        if (drawLines) {
          pass.setPipeline(pipelines.line);
          pass.setBindGroup(0, lineBindGroup);
          pass.setVertexBuffer(0, edgeBuffer);
          for (const run of runs) {
            if (run.edgeCount) pass.draw(EDGE_QUAD_VERTICES, run.edgeCount, 0, run.firstEdge);
          }
        }
        pass.end();
        timing?.resolve(encoder);
        if (capture) {
          const readCapture = prepareWebGpuCapture(device, encoder, currentTexture, format, canvas.width, canvas.height);
          device.queue.submit([encoder.finish()]);
          timing?.read();
          capturePromise = readCapture();
          return;
        }
        device.queue.submit([encoder.finish()]);
        timing?.read();
      } catch (error) {
        timing?.cancel(error);
        throw error;
      }
    },
    updateScene(next) {
      if (destroyed) throw new Error('The WebGPU renderer has been destroyed.');
      upload(next, false);
      geometry = drawRanges(next);
    },
    subscribeFailure(listener) {
      failureListeners.add(listener);
      return () => failureListeners.delete(listener);
    },
    async capture() {
      return capturePromise ? capturePromise : null;
    },
    async flush() {
      await device.queue.onSubmittedWorkDone();
    },
    destroy() {
      if (destroyed) return;
      destroyed = true;
      unsubscribeFailures();
      failureListeners.clear();
      multisampleTexture?.destroy();
      void device.queue.onSubmittedWorkDone().then(
        () => {
          vertexBuffer.destroy();
          edgeBuffer.destroy();
          uniformBuffer.destroy();
        },
        () => {
          vertexBuffer.destroy();
          edgeBuffer.destroy();
          uniformBuffer.destroy();
        },
      );
    },
    failure() {
      return failureMessage;
    },
  };
}

const periodicPipelines = new WeakMap<GPUDevice, Map<string, Promise<WebGpuPipelines>>>();

async function periodicPipeline(
  device: GPUDevice, format: GPUTextureFormat, shader: string, general = false,
): Promise<WebGpuPipelines> {
  let cache = periodicPipelines.get(device);
  if (!cache) {
    cache = new Map();
    periodicPipelines.set(device, cache);
  }
  const key = `${format}:${general}:${shader}`;
  const existing = cache.get(key);
  if (existing) return existing;
  const promise = (async () => {
    const module = device.createShaderModule({
      code: `${WGSL}\n${shader}\n${general ? GENERAL_PERIODIC_ENTRY_POINTS : PERIODIC_ENTRY_POINTS}`,
    });
    const errors = (await module.getCompilationInfo()).messages.filter((message) => message.type === 'error');
    if (errors.length) throw new Error(errors.map((message) => message.message).join('\n'));
    const target: GPUColorTargetState = {
      format,
      blend: {
        color: { srcFactor: 'src-alpha', dstFactor: 'one-minus-src-alpha' },
        alpha: { srcFactor: 'one', dstFactor: 'one-minus-src-alpha' },
      },
    };
    const [fill, line] = await Promise.all([
      device.createRenderPipelineAsync({
        layout: 'auto', vertex: { module, entryPoint: general ? 'periodicFill' : 'hexFill' },
        fragment: { module, entryPoint: 'fragmentMain', targets: [target] },
        primitive: { topology: 'triangle-list' }, multisample: { count: WEBGPU_SAMPLE_COUNT },
      }),
      device.createRenderPipelineAsync({
        layout: 'auto', vertex: { module, entryPoint: general ? 'periodicLine' : 'hexLine' },
        fragment: { module, entryPoint: 'lineFragmentMain', targets: [target] },
        primitive: { topology: 'triangle-list' }, multisample: { count: WEBGPU_SAMPLE_COUNT },
      }),
    ]);
    return { fill, line };
  })().catch((error) => {
    cache?.delete(key);
    throw error;
  });
  cache.set(key, promise);
  return promise;
}

export async function createWebGpuPeriodicRenderer(
  canvas: HTMLCanvasElement, window: HexWindow, assets: PeriodicShaderAssets,
  width: number, height: number, diagnostics: string[], allowFallbackAdapter = false,
  allowCapture = false,
): Promise<GpuRenderer & { environment: Partial<GpuEnvironment> }> {
  const { adapter, device } = await sharedWebGpuDevice(allowFallbackAdapter);
  const format = navigator.gpu.getPreferredCanvasFormat();
  const pipelines = await periodicPipeline(device, format, assets.shader);
  const context = canvas.getContext('webgpu');
  if (!context) throw new Error('Unable to create a WebGPU canvas context.');
  context.configure({
    device, format, alphaMode: 'opaque',
    usage: allowCapture ? GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC : GPUTextureUsage.RENDER_ATTACHMENT,
  });
  const uniformBuffer = device.createBuffer({ size: UNIFORM_BYTES, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
  const hexBuffer = device.createBuffer({ size: 48, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
  const bindGroupFor = (pipeline: GPURenderPipeline) => device.createBindGroup({
    layout: pipeline.getBindGroupLayout(0),
    entries: [
      { binding: 0, resource: { buffer: uniformBuffer } },
      { binding: 1, resource: { buffer: hexBuffer } },
    ],
  });
  const fillBindGroup = bindGroupFor(pipelines.fill);
  const lineBindGroup = bindGroupFor(pipelines.line);
  let multisampleTexture: GPUTexture | null = null;
  let capturePromise: Promise<Uint8ClampedArray> | null = null;
  let destroyed = false;
  let failureMessage: string | null = null;
  const listeners = new Set<(message: string) => void>();
  const unsubscribe = subscribeToWebGpuFailures(device, (message) => {
    if (destroyed) return;
    failureMessage = message;
    diagnostics.push(message);
    listeners.forEach((listener) => listener(message));
  });
  return {
    environment: {
      webgpuVendor: adapter.info.vendor, webgpuArchitecture: adapter.info.architecture,
      webgpuDescription: adapter.info.description, webgpuFallbackAdapter: adapter.info.isFallbackAdapter,
      webgpuTimestampQuery: adapter.features.has('timestamp-query'),
    },
    draw(options, capture = false) {
      if (destroyed) throw new Error('The WebGPU periodic renderer has been destroyed.');
      const ratio = Math.min(canvas.width / width, canvas.height / height);
      const pad = options.renderStyle.gridVisible ? options.renderStyle.gridWidth + 4 : 2;
      const frame = geometryFrameBounds(options, width, height, pad, pad);
      if (!containsGeometryBounds(window.bounds, frame)) {
        throw new Error('Experimental hexagonal view is outside its prepared coverage.');
      }
      const visible = hexWindowForBounds(
        options, frame, assets.metadata,
      );
      if (!visible) throw new Error('Experimental hexagonal view exceeds the supported precision range.');
      device.queue.writeBuffer(uniformBuffer, 0, gpuUniforms(options, width, height, ratio, visible.origin));
      const data = new ArrayBuffer(48);
      new Int32Array(data, 0, 4).set([visible.minI, visible.minJ, visible.countJ, 0]);
      const staticOptions = options.motion
        ? { ...options, motion: { ...options.motion, colors: 'off' as const, colorPhase: 0 } }
        : options;
      const color = rgbToHsl(sceneTileColorAt(staticOptions, 0, 0, 0));
      new Float32Array(data, 16, 8).set([
        options.tileSize / 2, 1 - Math.max(0, Math.min(0.9, options.renderStyle.groutWidth)),
        visible.pointy ? 1 : 0, 0, ...color, 0,
      ]);
      device.queue.writeBuffer(hexBuffer, 0, data);
      const texture = context.getCurrentTexture();
      if (!multisampleTexture || multisampleTexture.width !== texture.width ||
          multisampleTexture.height !== texture.height) {
        multisampleTexture?.destroy();
        multisampleTexture = device.createTexture({
          size: { width: texture.width, height: texture.height }, format,
          sampleCount: WEBGPU_SAMPLE_COUNT, usage: GPUTextureUsage.RENDER_ATTACHMENT,
        });
      }
      const grout = hexRgb(options.renderStyle.groutColor);
      const encoder = device.createCommandEncoder();
      const pass = encoder.beginRenderPass({
        colorAttachments: [{
          view: multisampleTexture.createView(), resolveTarget: texture.createView(),
          clearValue: { r: grout[0], g: grout[1], b: grout[2], a: 1 }, loadOp: 'clear', storeOp: 'discard',
        } satisfies GPURenderPassColorAttachment],
      });
      pass.setPipeline(pipelines.fill);
      pass.setBindGroup(0, fillBindGroup);
      pass.draw(18, visible.countI * visible.countJ);
      if (options.renderStyle.gridVisible) {
        pass.setPipeline(pipelines.line);
        pass.setBindGroup(0, lineBindGroup);
        pass.draw(EDGE_QUAD_VERTICES, visible.countI * visible.countJ * 3);
      }
      pass.end();
      const readCapture = capture
        ? prepareWebGpuCapture(device, encoder, texture, format, canvas.width, canvas.height) : null;
      device.queue.submit([encoder.finish()]);
      capturePromise = readCapture ? readCapture() : null;
    },
    updateScene() { throw new Error('A periodic renderer cannot accept packed geometry.'); },
    subscribeFailure(listener) { listeners.add(listener); return () => listeners.delete(listener); },
    async capture() { return capturePromise; },
    async flush() { await device.queue.onSubmittedWorkDone(); },
    destroy() {
      if (destroyed) return;
      destroyed = true;
      unsubscribe();
      listeners.clear();
      multisampleTexture?.destroy();
      void device.queue.onSubmittedWorkDone().then(
        () => { uniformBuffer.destroy(); hexBuffer.destroy(); },
        () => { uniformBuffer.destroy(); hexBuffer.destroy(); },
      );
    },
    failure() { return failureMessage; },
  };
}

export async function createWebGpuGeneralPeriodicRenderer(
  canvas: HTMLCanvasElement, type: PeriodicTiling, window: GeneralPeriodicWindow, assets: GeneralPeriodicAssets,
  width: number, height: number, diagnostics: string[], allowFallbackAdapter = false,
  allowCapture = false,
): Promise<GpuRenderer & { environment: Partial<GpuEnvironment> }> {
  const { adapter, device } = await sharedWebGpuDevice(allowFallbackAdapter);
  const format = navigator.gpu.getPreferredCanvasFormat();
  const pipelines = await periodicPipeline(device, format, assets.shader, true);
  const context = canvas.getContext('webgpu');
  if (!context) throw new Error('Unable to create a WebGPU canvas context.');
  context.configure({
    device, format, alphaMode: 'opaque',
    usage: allowCapture ? GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC : GPUTextureUsage.RENDER_ATTACHMENT,
  });
  const uniformBuffer = device.createBuffer({ size: UNIFORM_BYTES, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
  const periodicBuffer = device.createBuffer({ size: 96, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
  const bindGroupFor = (pipeline: GPURenderPipeline) => device.createBindGroup({
    layout: pipeline.getBindGroupLayout(0),
    entries: [
      { binding: 0, resource: { buffer: uniformBuffer } },
      { binding: 1, resource: { buffer: periodicBuffer } },
    ],
  });
  const fillBindGroup = bindGroupFor(pipelines.fill);
  const lineBindGroup = bindGroupFor(pipelines.line);
  let multisampleTexture: GPUTexture | null = null;
  let capturePromise: Promise<Uint8ClampedArray> | null = null;
  let destroyed = false;
  let failureMessage: string | null = null;
  const listeners = new Set<(message: string) => void>();
  const unsubscribe = subscribeToWebGpuFailures(device, (message) => {
    if (destroyed) return;
    failureMessage = message;
    diagnostics.push(message);
    listeners.forEach((listener) => listener(message));
  });
  return {
    environment: {
      webgpuVendor: adapter.info.vendor, webgpuArchitecture: adapter.info.architecture,
      webgpuDescription: adapter.info.description, webgpuFallbackAdapter: adapter.info.isFallbackAdapter,
      webgpuTimestampQuery: adapter.features.has('timestamp-query'),
    },
    draw(options, capture = false) {
      if (destroyed) throw new Error('The WebGPU periodic renderer has been destroyed.');
      const ratio = Math.min(canvas.width / width, canvas.height / height);
      const pad = options.renderStyle.gridVisible ? options.renderStyle.gridWidth + 4 : 2;
      const frame = geometryFrameBounds(options, width, height, pad, pad);
      if (!containsGeometryBounds(window.bounds, frame)) {
        throw new Error('Experimental periodic view is outside its prepared coverage.');
      }
      const visible = generalPeriodicWindowForBounds(type, options, frame, assets.metadata);
      if (!visible) throw new Error('Experimental periodic view exceeds its supported resource or precision range.');
      device.queue.writeBuffer(uniformBuffer, 0, gpuUniforms(options, width, height, ratio, visible.origin));
      const data = new ArrayBuffer(96);
      new Int32Array(data, 0, 4).set([visible.minI, visible.minJ, visible.countJ, assets.metadata.tiles.length]);
      const values = new Float32Array(data, 16);
      values.set(visible.frame.slice(0, 4), 0);
      values.set([
        1 - Math.max(0, Math.min(0.9, options.renderStyle.groutWidth)),
        options.patternParams?.truncationLevel ?? 1, assets.metadata.edgeCount, 0,
      ], 4);
      const staticOptions = options.motion
        ? { ...options, motion: { ...options.motion, colors: 'off' as const, colorPhase: 0 } }
        : options;
      for (let kind = 0; kind < 3; kind++) {
        values.set([...rgbToHsl(sceneTileColorAt(staticOptions, 0, 0, kind)), 0], 8 + kind * 4);
      }
      device.queue.writeBuffer(periodicBuffer, 0, data);
      const texture = context.getCurrentTexture();
      if (!multisampleTexture || multisampleTexture.width !== texture.width ||
          multisampleTexture.height !== texture.height) {
        multisampleTexture?.destroy();
        multisampleTexture = device.createTexture({
          size: { width: texture.width, height: texture.height }, format,
          sampleCount: WEBGPU_SAMPLE_COUNT, usage: GPUTextureUsage.RENDER_ATTACHMENT,
        });
      }
      const grout = hexRgb(options.renderStyle.groutColor);
      const encoder = device.createCommandEncoder();
      const pass = encoder.beginRenderPass({
        colorAttachments: [{
          view: multisampleTexture.createView(), resolveTarget: texture.createView(),
          clearValue: { r: grout[0], g: grout[1], b: grout[2], a: 1 }, loadOp: 'clear', storeOp: 'discard',
        } satisfies GPURenderPassColorAttachment],
      });
      pass.setPipeline(pipelines.fill);
      pass.setBindGroup(0, fillBindGroup);
      const cells = visible.countI * visible.countJ;
      pass.draw(Math.max(...assets.metadata.tiles.map((tile) => tile.length)) * 3,
        cells * assets.metadata.tiles.length);
      if (options.renderStyle.gridVisible) {
        pass.setPipeline(pipelines.line);
        pass.setBindGroup(0, lineBindGroup);
        pass.draw(EDGE_QUAD_VERTICES, cells * assets.metadata.edgeCount);
      }
      pass.end();
      const readCapture = capture
        ? prepareWebGpuCapture(device, encoder, texture, format, canvas.width, canvas.height) : null;
      device.queue.submit([encoder.finish()]);
      capturePromise = readCapture ? readCapture() : null;
    },
    updateScene() { throw new Error('A periodic renderer cannot accept packed geometry.'); },
    subscribeFailure(listener) { listeners.add(listener); return () => listeners.delete(listener); },
    async capture() { return capturePromise; },
    async flush() { await device.queue.onSubmittedWorkDone(); },
    destroy() {
      if (destroyed) return;
      destroyed = true;
      unsubscribe();
      listeners.clear();
      multisampleTexture?.destroy();
      void device.queue.onSubmittedWorkDone().then(
        () => { uniformBuffer.destroy(); periodicBuffer.destroy(); },
        () => { uniformBuffer.destroy(); periodicBuffer.destroy(); },
      );
    },
    failure() { return failureMessage; },
  };
}

export async function queryGpuEnvironment(): Promise<Partial<GpuEnvironment>> {
  const canvas = document.createElement('canvas');
  const environment: Partial<GpuEnvironment> = {};
  const gl = canvas.getContext('webgl2');
  if (gl) {
    const debug = gl.getExtension('WEBGL_debug_renderer_info');
    environment.webgl2Renderer = debug
      ? String(gl.getParameter(debug.UNMASKED_RENDERER_WEBGL))
      : String(gl.getParameter(gl.RENDERER));
    environment.webgl2Vendor = debug
      ? String(gl.getParameter(debug.UNMASKED_VENDOR_WEBGL))
      : String(gl.getParameter(gl.VENDOR));
  }
  if (navigator.gpu) {
    const adapter = await navigator.gpu.requestAdapter({ powerPreference: 'high-performance' });
    if (adapter) {
      environment.webgpuVendor = adapter.info.vendor;
      environment.webgpuArchitecture = adapter.info.architecture;
      environment.webgpuDescription = adapter.info.description;
      environment.webgpuFallbackAdapter = adapter.info.isFallbackAdapter;
      environment.webgpuTimestampQuery = adapter.features.has('timestamp-query');
    }
  }
  return environment;
}
