import { Point, Tile, TilingType, ColorScheme, PatternParameters, CustomPalette, MotionSettings, RotationCenter } from '@/types/tiling';
import { RenderStyle } from '@/types/tiling';
import { generatorRequest, getTiling } from './tilings';
import { Bounds, bbox, boundsIntersect, centroid, makeTile } from './tilings/geometry';
import { filterGeneratorBuffer, forEachGeneratorRecord, GeneratorRequest } from './tilings/generator-boundary';
import { nativeGeneratorBackend } from './tilings/generator-backends';
import { customTileColorAt, cycleTileColorAt, positionHashAt } from './creative';
import { adaptiveTileSize, AMMANN_MAX_LINES, PENROSE_TILE_BUDGET } from './tilings/detail';
import { NativeGeneratorLimitError } from './lean-native';

let geometryObserver: ((type: TilingType, tiles: number, start: number, duration: number) => void) | null = null;

export function setGeometryObserver(observer: typeof geometryObserver): void {
  geometryObserver = observer;
}

export interface RenderOptions {
  zoomLevel: number;
  panX: number;
  panY: number;
  colorScheme: ColorScheme;
  customPalette?: CustomPalette;
  motion?: MotionSettings;
  renderStyle: RenderStyle;
  tileSize: number;
  rotation: number;
  rotationCenter: RotationCenter;
  patternParams?: PatternParameters;
}

export function renderRotation(options: RenderOptions): number {
  return options.rotation + (options.motion?.rotate ? options.motion.rotationPhase * 360 : 0);
}

export function rotatePoint(point: Point, angle: number): Point {
  const cos = Math.cos(angle);
  const sin = Math.sin(angle);
  return { x: point.x * cos - point.y * sin, y: point.x * sin + point.y * cos };
}

export function effectivePan(options: RenderOptions): Point {
  const pan = { x: options.panX, y: options.panY };
  return options.rotationCenter === 'pattern'
    ? rotatePoint(pan, -renderRotation(options) * Math.PI / 180)
    : pan;
}

export function panForRotationCenter(options: RenderOptions, center: RotationCenter): Point {
  const pan = { x: options.panX, y: options.panY };
  if (center === options.rotationCenter) return pan;
  const angle = renderRotation(options) * Math.PI / 180;
  return rotatePoint(pan, center === 'pattern' ? angle : -angle);
}

export function panDeltaToScreen(delta: Point, options: RenderOptions): Point {
  const rotated = options.rotationCenter === 'view'
    ? rotatePoint(delta, renderRotation(options) * Math.PI / 180)
    : delta;
  return { x: rotated.x * options.zoomLevel, y: rotated.y * options.zoomLevel };
}

export function sceneTileColor(options: RenderOptions, tile: Tile): string {
  return sceneTileColorAt(options, tile.center.x, tile.center.y, tile.colorIndex);
}

export function sceneTileColorAt(
  options: RenderOptions, centerX: number, centerY: number, colorIndex?: number,
): string {
  let color: string;
  if (options.colorScheme === 'custom') {
    if (!options.customPalette) throw new Error('Custom palette settings are required');
    color = customTileColorAt(options.customPalette, centerX, centerY, colorIndex, options.tileSize);
  } else {
    color = getTileColorAt(options.colorScheme, centerX, centerY, colorIndex);
  }
  return options.motion ? cycleTileColorAt(color, centerX, centerY, options.motion) : color;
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

const gridChunkSize = 32;
const gridChunkBounds = new WeakMap<SceneGeometry[], Float64Array>();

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

/**
 * Canvas renderer. Tile generation lives in pure generators (see
 * `lib/tilings/`); this class computes the visible world-space bounds from
 * the view transform, asks the generator for tiles, and draws them.
 *
 * The renderer can draw into a buffer larger than the viewport: `padX/padY`
 * add rendered margin on each side (used for pan double-buffering).
 *
 * World→screen transform (screen-space point s for world point w):
 * The rotation center determines whether pan is applied before or after rotation.
 */
export class TilingRenderer {
  private ctx: CanvasRenderingContext2D;
  private viewWidth: number;
  private viewHeight: number;
  private padX: number;
  private padY: number;

  constructor(
    ctx: CanvasRenderingContext2D,
    viewWidth: number,
    viewHeight: number,
    padX = 0,
    padY = 0
  ) {
    this.ctx = ctx;
    this.viewWidth = viewWidth;
    this.viewHeight = viewHeight;
    this.padX = padX;
    this.padY = padY;
  }

  public prepareGeometryAsync(type: TilingType, options: RenderOptions): Promise<SceneGeometry[]> {
    return generateGeometryAsync(type, options, this.viewWidth, this.viewHeight, this.padX, this.padY);
  }

  public async renderTilingAsync(
    type: TilingType,
    options: RenderOptions,
  ): Promise<{ tileCount: number; renderTime: number }> {
    const startTime = performance.now();
    const scene = await this.prepareGeometryAsync(type, options);
    return this.renderGeometry(scene, options, startTime);
  }

  public renderGeometry(scene: SceneGeometry[], options: RenderOptions, startTime = performance.now()): { tileCount: number; renderTime: number } {
    const { zoomLevel: zoom } = options;
    const pan = effectivePan(options);
    const rotation = renderRotation(options);
    const theta = (rotation * Math.PI) / 180;
    const cx = this.viewWidth / 2;
    const cy = this.viewHeight / 2;
    const bufW = this.viewWidth + 2 * this.padX;
    const bufH = this.viewHeight + 2 * this.padY;

    // Clear the full buffer.
    this.ctx.fillStyle = options.renderStyle.groutColor;
    this.ctx.fillRect(0, 0, bufW, bufH);

    this.ctx.save();
    this.ctx.translate(this.padX + cx, this.padY + cy);
    this.ctx.rotate(theta);
    this.ctx.scale(zoom, zoom);
    this.ctx.translate(pan.x - cx, pan.y - cy);

    let drawn = 0;
    for (const { tile, vertices } of scene) {
      this.ctx.beginPath();
      this.ctx.moveTo(vertices[0].x, vertices[0].y);
      for (let i = 1; i < vertices.length; i++) {
        this.ctx.lineTo(vertices[i].x, vertices[i].y);
      }
      this.ctx.closePath();
      this.ctx.fillStyle = sceneTileColor(options, tile);
      this.ctx.fill();
      drawn++;
    }
    if (options.renderStyle.gridVisible) {
      this.ctx.strokeStyle = options.renderStyle.gridColor;
      this.ctx.lineWidth = options.renderStyle.gridWidth / zoom;
      for (const { tile } of scene) {
        this.ctx.beginPath();
        this.ctx.moveTo(tile.vertices[0].x, tile.vertices[0].y);
        for (let i = 1; i < tile.vertices.length; i++) {
          this.ctx.lineTo(tile.vertices[i].x, tile.vertices[i].y);
        }
        this.ctx.closePath();
        this.ctx.strokeStyle = options.renderStyle.gridColor;
        this.ctx.stroke();
      }
    }

    this.ctx.restore();

    const renderTime = performance.now() - startTime;
    return { tileCount: drawn, renderTime };
  }

  public async renderGeometryAsync(
    scene: SceneGeometry[],
    options: RenderOptions,
    isCurrent: () => boolean,
    gridOnly = false,
  ): Promise<{ tileCount: number; renderTime: number } | null> {
    const startTime = performance.now();
    const { zoomLevel: zoom } = options;
    const pan = effectivePan(options);
    const cx = this.viewWidth / 2;
    const cy = this.viewHeight / 2;
    const origin = scene[0]?.tile.center ?? { x: 0, y: 0 };
    if (!gridOnly) {
      this.ctx.fillStyle = options.renderStyle.groutColor;
      this.ctx.fillRect(0, 0, this.viewWidth + 2 * this.padX, this.viewHeight + 2 * this.padY);
    }
    this.ctx.save();
    try {
      this.ctx.translate(this.padX + cx, this.padY + cy);
      this.ctx.rotate(renderRotation(options) * Math.PI / 180);
      this.ctx.scale(zoom, zoom);
      this.ctx.translate(pan.x - cx + origin.x, pan.y - cy + origin.y);
      let sliceStart = performance.now();
      const yieldIfNeeded = async (): Promise<boolean> => {
        await new Promise<void>((resolve) => setTimeout(resolve, 0));
        sliceStart = performance.now();
        return isCurrent();
      };
      if (!gridOnly) {
        for (let i = 0; i < scene.length; i++) {
          if ((i & 127) === 0 && (!isCurrent() ||
              (performance.now() - sliceStart >= 8 && !await yieldIfNeeded()))) return null;
          const { tile, vertices } = scene[i];
          this.ctx.beginPath();
          this.ctx.moveTo(vertices[0].x - origin.x, vertices[0].y - origin.y);
          for (let j = 1; j < vertices.length; j++) this.ctx.lineTo(vertices[j].x - origin.x, vertices[j].y - origin.y);
          this.ctx.closePath();
          this.ctx.fillStyle = sceneTileColor(options, tile);
          this.ctx.fill();
        }
      }
      if (options.renderStyle.gridVisible) {
        this.ctx.strokeStyle = options.renderStyle.gridColor;
        this.ctx.lineWidth = options.renderStyle.gridWidth / zoom;
        let chunks = gridOnly ? gridChunkBounds.get(scene) : undefined;
        const building = gridOnly && !chunks;
        if (building) chunks = new Float64Array(Math.ceil(scene.length / gridChunkSize) * 4);
        const matrix = chunks ? this.ctx.getTransform() : null;
        const stroke = this.ctx.lineWidth * Math.max(1, this.ctx.miterLimit) / 2;
        // Bound mitered strokes in device pixels, with room for antialiasing.
        const marginX = matrix ? Math.hypot(matrix.a, matrix.c) * stroke + 2 : 0;
        const marginY = matrix ? Math.hypot(matrix.b, matrix.d) * stroke + 2 : 0;
        for (let i = 0; i < scene.length; i++) {
          if ((i & 127) === 0 && (!isCurrent() ||
              (performance.now() - sliceStart >= 8 && !await yieldIfNeeded()))) return null;
          if (chunks && matrix && i % gridChunkSize === 0) {
            const index = i / gridChunkSize * 4;
            if (building) {
              let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
              for (let j = i; j < Math.min(i + gridChunkSize, scene.length); j++) {
                for (const point of scene[j].tile.vertices) {
                  const x = point.x - origin.x, y = point.y - origin.y;
                  minX = Math.min(minX, x); minY = Math.min(minY, y);
                  maxX = Math.max(maxX, x); maxY = Math.max(maxY, y);
                }
              }
              chunks[index] = minX; chunks[index + 1] = minY;
              chunks[index + 2] = maxX; chunks[index + 3] = maxY;
            }
            const minX = chunks[index], minY = chunks[index + 1];
            const maxX = chunks[index + 2], maxY = chunks[index + 3];
            const x = minX + (maxX - minX) / 2, y = minY + (maxY - minY) / 2;
            const hx = (maxX - minX) / 2, hy = (maxY - minY) / 2;
            const screenX = matrix.a * x + matrix.c * y + matrix.e;
            const screenY = matrix.b * x + matrix.d * y + matrix.f;
            const roundoff = Number.EPSILON * 64 * (
              Math.abs(matrix.e) + Math.abs(matrix.f) +
              (Math.abs(matrix.a) + Math.abs(matrix.b)) * (Math.abs(x) + hx) +
              (Math.abs(matrix.c) + Math.abs(matrix.d)) * (Math.abs(y) + hy)
            );
            const rx = Math.abs(matrix.a) * hx + Math.abs(matrix.c) * hy +
              marginX + roundoff;
            const ry = Math.abs(matrix.b) * hx + Math.abs(matrix.d) * hy +
              marginY + roundoff;
            if (screenX + rx < 0 || screenX - rx > this.ctx.canvas.width ||
                screenY + ry < 0 || screenY - ry > this.ctx.canvas.height) {
              i = Math.min(i + gridChunkSize, scene.length) - 1;
              continue;
            }
          }
          const { vertices } = scene[i].tile;
          this.ctx.beginPath();
          this.ctx.moveTo(vertices[0].x - origin.x, vertices[0].y - origin.y);
          for (let j = 1; j < vertices.length; j++) this.ctx.lineTo(vertices[j].x - origin.x, vertices[j].y - origin.y);
          this.ctx.closePath();
          this.ctx.stroke();
        }
        if (chunks && building) gridChunkBounds.set(scene, chunks);
      }
      return { tileCount: scene.length, renderTime: performance.now() - startTime };
    } finally {
      this.ctx.restore();
    }
  }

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

export function getTileColor(colorScheme: ColorScheme, tile: Tile): string {
  return getTileColorAt(colorScheme, tile.center.x, tile.center.y, tile.colorIndex);
}

export function getTileColorAt(
  colorScheme: ColorScheme, centerX: number, centerY: number, colorIndex?: number,
): string {
  // Shape-class index when the generator provides one (e.g. thick vs thin
  // Penrose rhombi); otherwise a stable position-based hash.
  const index = colorIndex !== undefined ? colorIndex : positionHashAt(centerX, centerY);
  switch (colorScheme) {
    case 'custom':
      throw new Error('Custom palette settings are required');
    case 'rainbow': {
      const hue = (index * 137.508) % 360; // golden angle
      return `hsl(${hue}, 70%, 85%)`;
    }
    case 'monochrome': {
      const lightness = 50 + (index % 5) * 10;
      return `hsl(0, 0%, ${lightness}%)`;
    }
    case 'pastel': {
      const pastelColors = ['#FFB3BA', '#BAFFC9', '#BAE1FF', '#FFFFBA', '#FFDFBA'];
      return pastelColors[index % pastelColors.length];
    }
    case 'ocean': {
      const oceanColors = ['#0077BE', '#00A8CC', '#7BC8F6', '#4F94CD', '#5F9EA0'];
      return oceanColors[index % oceanColors.length];
    }
    case 'sunset': {
      const sunsetColors = ['#FF6B35', '#F7931E', '#FFD23F', '#FE7F2D', '#FCCA46'];
      return sunsetColors[index % sunsetColors.length];
    }
    case 'forest': {
      const forestColors = ['#228B22', '#32CD32', '#90EE90', '#98FB98', '#00FF7F'];
      return forestColors[index % forestColors.length];
    }
    case 'neon': {
      const neonColors = ['#FF0080', '#00FFFF', '#FFFF00', '#FF8000', '#8000FF'];
      return neonColors[index % neonColors.length];
    }
    case 'earth': {
      const earthColors = ['#8B4513', '#D2691E', '#CD853F', '#DEB887', '#F4A460'];
      return earthColors[index % earthColors.length];
    }
    case 'gradient': {
      const gradientHue = 240 - (index % 20) * 12; // blue to red
      return `hsl(${gradientHue}, 70%, 75%)`;
    }
    default: {
      // Default: light blue shades varying slightly by shape class/position.
      const defaultShades = ['#E3F2FD', '#D0E8FA', '#BBDEFB', '#DBEDFC'];
      return defaultShades[index % defaultShades.length];
    }
  }
}
