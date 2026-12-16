import { bbox, boundsIntersect, centroid, makeTile, type Bounds } from '@/tilings/generate/polygon';
import type { Point, Tile } from '@/tilings/generate/polygon';
import { filterGeneratorBuffer, forEachGeneratorRecord, type GeneratorRequest } from '@/tilings/generate/boundary';
import { nativeGeneratorBackend } from '@/tilings/generate/backends';
import { generatorRequest, getTiling } from '@/tilings/generate/registry';
import { adaptiveTileSize, AMMANN_MAX_LINES, PENROSE_TILE_BUDGET } from '@/tilings/generate/detail';
import type { TilingType } from '@/tilings/generate/types';
import { NativeGeneratorLimitError } from '@/lean/core';
import type { RenderOptions } from './state';
import { sceneTileColor } from './color';
import { effectivePan, renderRotation } from './view-transform';

let geometryObserver: ((type: TilingType, tiles: number, start: number, duration: number) => void) | null = null;

export function setGeometryObserver(observer: typeof geometryObserver): void {
  geometryObserver = observer;
}

// Preserve overlapping P2/P3 world-space tiles across rebuilds; `vertices` are fills.
// Concave P1 fills may be grout-inset; grids use original edges at fixed-pixel width.
export interface SceneGeometry {
  tile: Tile;
  vertices: Point[];
}

export interface SceneGeometrySource {
  readonly length: number;
  forEach(visit: (geometry: SceneGeometry, index: number) => void): void;
}

export interface FlatBufferSceneGeometrySource extends SceneGeometrySource {
  readonly flatBuffer: Float64Array;
  readonly generatorRequest: GeneratorRequest;
  readonly groutSpacing: number;
}

export async function withAdaptivePeriodicPadding<T>(
  type: TilingType, options: RenderOptions, padX: number, padY: number,
  generate: (padX: number, padY: number) => Promise<T>,
): Promise<{ value: T; padX: number; padY: number }> {
  try {
    return { value: await generate(padX, padY), padX, padY };
  } catch (error) {
    if (!(error instanceof NativeGeneratorLimitError) || type === 'penrose' || type === 'ammann-beenker') throw error;
    const minimum = options.renderStyle.gridVisible ? options.renderStyle.gridWidth + 4 : 2;
    const reducedX = Math.min(padX, minimum);
    const reducedY = Math.min(padY, minimum);
    if (reducedX === padX && reducedY === padY) throw error;
    return { value: await generate(reducedX, reducedY), padX: reducedX, padY: reducedY };
  }
}

export async function generateGeometryAsync(
  type: TilingType,
  options: RenderOptions,
  viewWidth: number,
  viewHeight: number,
  padX = 0,
  padY = 0
): Promise<SceneGeometry[]> {
  const started = geometryObserver ? performance.now() : null;
  const generationBounds = geometryGenerationBounds(type, options, viewWidth, viewHeight, padX, padY);
  const detailBounds = geometryDetailBounds(type, options, viewWidth, viewHeight);
  const tiles = await getTiling(type).generate(
    generationBounds, options.tileSize, options.patternParams ?? {}, detailBounds,
  );
  return finishGeometry(type, options, viewWidth, viewHeight, padX, padY, tiles, started);
}

/** Streams flat generator records as transient geometry instead of retaining a whole object scene. */
export async function generateFlatGeometryAsync(
  type: TilingType,
  options: RenderOptions,
  viewWidth: number,
  viewHeight: number,
  padX = 0,
  padY = 0,
): Promise<FlatBufferSceneGeometrySource> {
  const bounds = geometryGenerationBounds(type, options, viewWidth, viewHeight, padX, padY);
  const detailBounds = geometryDetailBounds(type, options, viewWidth, viewHeight);
  const request = generatorRequest(type, bounds, options.tileSize, options.patternParams ?? {}, detailBounds);
  const visibleBounds = geometryVisibleBounds(type, options, viewWidth, viewHeight, padX, padY);
  const generated = await nativeGeneratorBackend.generate(request);
  const values = sameBounds(bounds, visibleBounds)
    ? generated
    : filterGeneratorBuffer(generated, { ...request, bounds: visibleBounds });
  return sceneGeometryFromBuffer(values, request, options);
}

export function sceneGeometryFromBuffer(
  values: Float64Array, request: GeneratorRequest, options: RenderOptions,
): FlatBufferSceneGeometrySource {
  let length = 0;
  forEachGeneratorRecord(values, request, () => { length++; });
  const spacing = Math.max(0, Math.min(0.9, options.renderStyle.groutWidth));
  return {
    length,
    flatBuffer: values,
    generatorRequest: request,
    groutSpacing: spacing,
    forEach(visit) {
      let tileIndex = 0;
      forEachGeneratorRecord(values, request, (offset, count, kind) => {
        const vertices: Point[] = [];
        for (let i = 0; i < count; i++) {
          vertices.push({ x: values[offset + i * 2], y: values[offset + i * 2 + 1] });
        }
        const tile = makeTile(vertices, kind);
        visit({ tile, vertices: spacing > 0 ? shrinkTile(vertices, spacing) : vertices }, tileIndex++);
      });
    },
  };
}

function sameBounds(a: Bounds, b: Bounds): boolean {
  return a.minX === b.minX && a.minY === b.minY && a.maxX === b.maxX && a.maxY === b.maxY;
}

function finishGeometry(
  type: TilingType,
  options: RenderOptions,
  viewWidth: number,
  viewHeight: number,
  padX: number,
  padY: number,
  tiles: Tile[],
  started: number | null,
): SceneGeometry[] {
  if (started !== null) geometryObserver?.(type, tiles.length, started, performance.now() - started);
  const spacing = Math.max(0, Math.min(0.9, options.renderStyle.groutWidth));
  const bounds = geometryVisibleBounds(type, options, viewWidth, viewHeight, padX, padY);
  return tiles
    .filter((tile) => boundsIntersect(bbox(tile.vertices), bounds))
    .map((tile) => ({
      tile,
      vertices: spacing > 0 ? shrinkTile(tile.vertices, spacing) : tile.vertices,
    }));
}

export function geometryVisibleBounds(
  type: TilingType,
  options: RenderOptions,
  viewWidth: number,
  viewHeight: number,
  padX = 0,
  padY = 0,
): Bounds {
  const theta = (renderRotation(options) * Math.PI) / 180;
  const pan = effectivePan(options);
  return options.motion?.rotate
    ? computeRotationBounds(viewWidth, viewHeight, padX, padY, options.zoomLevel, pan.x, pan.y)
    : computeWorldBounds(viewWidth, viewHeight, padX, padY, options.zoomLevel, pan.x, pan.y, theta);
}

export function geometryFrameBounds(
  options: RenderOptions,
  viewWidth: number,
  viewHeight: number,
  padX = 0,
  padY = 0,
): Bounds {
  const pan = effectivePan(options);
  return computeWorldBounds(viewWidth, viewHeight, padX, padY, options.zoomLevel,
    pan.x, pan.y, renderRotation(options) * Math.PI / 180);
}

export function containsGeometryBounds(outer: Bounds, inner: Bounds): boolean {
  return inner.minX >= outer.minX && inner.maxX <= outer.maxX &&
    inner.minY >= outer.minY && inner.maxY <= outer.maxY;
}

export function geometryDetailBounds(
  type: TilingType, options: RenderOptions, width: number, height: number,
): Bounds {
  if (type === 'penrose' && options.patternParams?.penroseType !== 'P1') {
    return penroseReferenceBounds(options, width, height);
  }
  return geometryVisibleBounds(type, options, width, height, width * 0.75, height * 0.75);
}

export function geometryDetailSize(
  type: TilingType, options: RenderOptions, width: number, height: number,
): number {
  if (type !== 'penrose' && type !== 'ammann-beenker') return options.tileSize;
  const bounds = geometryDetailBounds(type, options, width, height);
  const spanX = bounds.maxX - bounds.minX;
  const spanY = bounds.maxY - bounds.minY;
  if (type === 'ammann-beenker') {
    return adaptiveTileSize(options.tileSize, Math.max(spanX, spanY) / (2 * AMMANN_MAX_LINES));
  }
  const base = options.tileSize * ((1 + Math.sqrt(5)) / 2) ** (4 - Math.round(options.patternParams?.iterations ?? 4));
  if (options.patternParams?.penroseType !== 'P1') return base;
  return adaptiveTileSize(base, Math.sqrt(spanX * spanY / PENROSE_TILE_BUDGET));
}

// Counts tiles whose bounding circle overlaps the current frame's viewport.
export function countVisibleTiles(
  scene: SceneGeometrySource, options: RenderOptions, viewWidth: number, viewHeight: number,
): number {
  const theta = (renderRotation(options) * Math.PI) / 180;
  const cos = Math.cos(theta);
  const sin = Math.sin(theta);
  const pan = effectivePan(options);
  const cx = viewWidth / 2;
  const cy = viewHeight / 2;
  const zoom = options.zoomLevel;
  let visible = 0;
  scene.forEach(({ tile }) => {
    const box = bbox(tile.vertices);
    const radius = Math.hypot(box.maxX - box.minX, box.maxY - box.minY) / 2 * zoom;
    const dx = (box.minX + box.maxX) / 2 - cx + pan.x;
    const dy = (box.minY + box.maxY) / 2 - cy + pan.y;
    const x = (dx * cos - dy * sin) * zoom + cx;
    const y = (dx * sin + dy * cos) * zoom + cy;
    if (x + radius >= 0 && x - radius <= viewWidth && y + radius >= 0 && y - radius <= viewHeight) visible++;
  });
  return visible;
}

function penroseReferenceBounds(options: RenderOptions, width: number, height: number): Bounds {
  const pan = effectivePan(options);
  const buffered = computeWorldBounds(width, height, width * 0.75, height * 0.75,
    options.zoomLevel, pan.x, pan.y, options.rotation * Math.PI / 180);
  const rotating = computeRotationBounds(width, height, 0, 0, options.zoomLevel, pan.x, pan.y);
  const margin = 2 / options.zoomLevel;
  return {
    minX: Math.min(buffered.minX, rotating.minX) - margin,
    minY: Math.min(buffered.minY, rotating.minY) - margin,
    maxX: Math.max(buffered.maxX, rotating.maxX) + margin,
    maxY: Math.max(buffered.maxY, rotating.maxY) + margin,
  };
}

export function geometryGenerationBounds(
  type: TilingType,
  options: RenderOptions,
  viewWidth: number,
  viewHeight: number,
  padX = 0,
  padY = 0,
): Bounds {
  const bounds = geometryVisibleBounds(type, options, viewWidth, viewHeight, padX, padY);
  let generationBounds = bounds;
  if (type === 'penrose' && options.patternParams?.penroseType === 'P1') {
    // Keep detail and seed coverage consistent across renderers and exports.
    const reference = geometryDetailBounds(type, options, viewWidth, viewHeight);
    generationBounds = {
      minX: Math.min(bounds.minX, reference.minX),
      minY: Math.min(bounds.minY, reference.minY),
      maxX: Math.max(bounds.maxX, reference.maxX),
      maxY: Math.max(bounds.maxY, reference.maxY),
    };
  }
  return generationBounds;
}

export async function generateSceneAsync(
  type: TilingType,
  options: RenderOptions,
  viewWidth: number,
  viewHeight: number,
  padX = 0,
  padY = 0
): Promise<{ tile: Tile; vertices: Point[]; color: string }[]> {
  return (await generateGeometryAsync(type, options, viewWidth, viewHeight, padX, padY))
    .map(({ tile, vertices }) => ({ tile, vertices, color: sceneTileColor(options, tile) }));
}

function computeRotationBounds(
  width: number, height: number, padX: number, padY: number, zoom: number, panX: number, panY: number
): Bounds {
  const radius = Math.hypot(width / 2 + padX, height / 2 + padY) / zoom + 2;
  const cx = width / 2 - panX;
  const cy = height / 2 - panY;
  return { minX: cx - radius, maxX: cx + radius, minY: cy - radius, maxY: cy + radius };
}

function computeWorldBounds(
  viewWidth: number, viewHeight: number, padX: number, padY: number,
  zoom: number, panX: number, panY: number, theta: number
): Bounds {
  const cx = viewWidth / 2;
  const cy = viewHeight / 2;
  const corners: Point[] = [
    { x: -padX, y: -padY },
    { x: viewWidth + padX, y: -padY },
    { x: viewWidth + padX, y: viewHeight + padY },
    { x: -padX, y: viewHeight + padY },
  ];
  const cos = Math.cos(-theta);
  const sin = Math.sin(-theta);
  const world = corners.map((s) => {
    const dx = (s.x - cx) / zoom;
    const dy = (s.y - cy) / zoom;
    return {
      x: dx * cos - dy * sin + cx - panX,
      y: dx * sin + dy * cos + cy - panY,
    };
  });
  const box = bbox(world);
  return { minX: box.minX - 2, minY: box.minY - 2, maxX: box.maxX + 2, maxY: box.maxY + 2 };
}

/** Shrink tile vertices toward the centroid (universal "grout" spacing). */
function shrinkTile(vertices: Point[], spacing: number): Point[] {
  const c = centroid(vertices);
  const f = 1 - spacing;
  return vertices.map((v) => ({
    x: c.x + (v.x - c.x) * f,
    y: c.y + (v.y - c.y) * f,
  }));
}
