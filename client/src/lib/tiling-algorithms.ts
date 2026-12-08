import { Point, Tile, TilingType, ColorScheme, PatternParameters, CustomPalette, MotionSettings } from '@/types/tiling';
import { RenderStyle } from '@/types/tiling';
import { getTiling } from './tilings';
import { Bounds, bbox, boundsIntersect, centroid } from './tilings/geometry';
import { customTileColor, cycleTileColor, positionHash } from './creative';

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
  patternParams?: PatternParameters;
}

export function renderRotation(options: RenderOptions): number {
  return options.rotation + (options.motion?.rotate ? options.motion.rotationPhase * 360 : 0);
}

export function sceneTileColor(options: RenderOptions, tile: Tile): string {
  let color: string;
  if (options.colorScheme === 'custom') {
    if (!options.customPalette) throw new Error('Custom palette settings are required');
    color = customTileColor(options.customPalette, tile, options.tileSize);
  } else {
    color = getTileColor(options.colorScheme, tile);
  }
  return options.motion ? cycleTileColor(color, tile, options.motion) : color;
}

export interface SceneGeometry {
  tile: Tile;
  vertices: Point[];
}

export function generateGeometry(
  type: TilingType,
  options: RenderOptions,
  viewWidth: number,
  viewHeight: number,
  padX = 0,
  padY = 0
): SceneGeometry[] {
  const generationBounds = geometryGenerationBounds(type, options, viewWidth, viewHeight, padX, padY);
  const tiles = getTiling(type).generate(generationBounds, options.tileSize, options.patternParams ?? {});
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
  return options.motion?.rotate
    ? computeRotationBounds(viewWidth, viewHeight, padX, padY, options.zoomLevel, options.panX, options.panY)
    : computeWorldBounds(viewWidth, viewHeight, padX, padY, options.zoomLevel, options.panX, options.panY, theta);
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
  if (type === 'penrose' && options.patternParams?.penroseType !== 'P1') {
    // Keep the area-based detail adjustment consistent when changing buffers
    // for animation or exporting a current frame.
    const buffered = computeWorldBounds(viewWidth, viewHeight, viewWidth * 0.75, viewHeight * 0.75,
      options.zoomLevel, options.panX, options.panY, options.rotation * Math.PI / 180);
    const rotating = computeRotationBounds(viewWidth, viewHeight, 0, 0,
      options.zoomLevel, options.panX, options.panY);
    const roundingMargin = 2 / options.zoomLevel;
    generationBounds = {
      minX: Math.min(bounds.minX, Math.min(buffered.minX, rotating.minX) - roundingMargin),
      minY: Math.min(bounds.minY, Math.min(buffered.minY, rotating.minY) - roundingMargin),
      maxX: Math.max(bounds.maxX, Math.max(buffered.maxX, rotating.maxX) + roundingMargin),
      maxY: Math.max(bounds.maxY, Math.max(buffered.maxY, rotating.maxY) + roundingMargin),
    };
  }
  return generationBounds;
}

export function generateScene(
  type: TilingType,
  options: RenderOptions,
  viewWidth: number,
  viewHeight: number,
  padX = 0,
  padY = 0
): { tile: Tile; vertices: Point[]; color: string }[] {
  return generateGeometry(type, options, viewWidth, viewHeight, padX, padY)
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
 *   s = R(rotation) · zoom · (w + pan − c) + c          with c = view center
 * so panning moves the pattern in world units and zooming/rotating pivot
 * around the canvas center.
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

  public renderTiling(
    type: TilingType,
    options: RenderOptions
  ): { tileCount: number; renderTime: number } {
    const startTime = performance.now();
    const scene = this.prepareGeometry(type, options);
    return this.renderGeometry(scene, options, startTime);
  }

  public prepareGeometry(type: TilingType, options: RenderOptions): SceneGeometry[] {
    return generateGeometry(type, options, this.viewWidth, this.viewHeight, this.padX, this.padY);
  }

  public renderGeometry(scene: SceneGeometry[], options: RenderOptions, startTime = performance.now()): { tileCount: number; renderTime: number } {
    const { zoomLevel: zoom, panX, panY } = options;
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
    this.ctx.translate(panX - cx, panY - cy);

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
  // Shape-class index when the generator provides one (e.g. thick vs thin
  // Penrose rhombi); otherwise a stable position-based hash.
  const index = tile.colorIndex !== undefined
    ? tile.colorIndex
    : positionHash(tile.center);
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
