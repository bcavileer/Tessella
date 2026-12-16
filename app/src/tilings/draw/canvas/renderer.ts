import type { Point, Tile } from '@/tilings/generate/polygon';
import type { TilingType } from '@/tilings/generate/types';
import type { RenderOptions } from '@/tilings/scene/state';
import { effectivePan, renderRotation } from '@/tilings/scene/view-transform';
import { sceneTileColor } from '@/tilings/scene/color';
import { generateGeometryAsync, type SceneGeometry } from '@/tilings/scene/visible-geometry';

const gridChunkSize = 32;
const gridChunkBounds = new WeakMap<SceneGeometry[], Float64Array>();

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
