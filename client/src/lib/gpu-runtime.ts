import { createWebGl2Renderer, createWebGpuRenderer, GpuRenderer, packScene } from '@/lib/gpu-renderer';
import { generateGeometry, RenderOptions, renderRotation } from '@/lib/tiling-algorithms';
import { TilingType } from '@/types/tiling';

export type InteractiveRendererKind = 'webgpu' | 'webgl2' | 'canvas';
type GpuKind = Exclude<InteractiveRendererKind, 'canvas'>;

export interface GpuRuntimeResult {
  kind: InteractiveRendererKind;
  tileCount: number;
  renderTime: number;
  diagnostics: string[];
  fallback: string | null;
}

interface ActiveGpu {
  kind: GpuKind;
  canvas: HTMLCanvasElement;
  renderer: GpuRenderer;
  geometryKey: string;
  panX: number;
  panY: number;
  tileCount: number;
}

function requestedRenderer(search = window.location.search): InteractiveRendererKind | null {
  const value = new URLSearchParams(search).get('renderer');
  return value === 'webgpu' || value === 'webgl2' || value === 'canvas' ? value : null;
}

function geometryKey(type: TilingType, options: RenderOptions): string {
  return JSON.stringify({
    type,
    zoomLevel: options.zoomLevel,
    tileSize: options.tileSize,
    rotation: options.rotation,
    colorScheme: options.colorScheme,
    customPalette: options.customPalette,
    patternParams: options.patternParams,
    motion: { rotate: options.motion?.rotate ?? false, colors: options.motion?.colors ?? 'off' },
    renderStyle: {
      groutWidth: options.renderStyle.groutWidth,
      gridVisible: options.renderStyle.gridVisible,
      gridColor: options.renderStyle.gridColor,
    },
  });
}

function panFits(active: ActiveGpu, options: RenderOptions, width: number, height: number): boolean {
  const theta = renderRotation(options) * Math.PI / 180;
  const dwx = options.panX - active.panX;
  const dwy = options.panY - active.panY;
  const dx = (dwx * Math.cos(theta) - dwy * Math.sin(theta)) * options.zoomLevel;
  const dy = (dwx * Math.sin(theta) + dwy * Math.cos(theta)) * options.zoomLevel;
  return Math.abs(dx) <= width * 0.7 && Math.abs(dy) <= height * 0.7;
}

export class InteractiveGpuRuntime {
  private active: ActiveGpu | null = null;
  private diagnostics: string[] = [];
  private fallback: string | null = null;
  private forced = requestedRenderer();
  private disabled = new Set<GpuKind>();
  private width = 0;
  private height = 0;
  private ratio = 1;

  async render(
    type: TilingType,
    options: RenderOptions,
    width: number,
    height: number,
    ratio: number,
    surfaces: Record<GpuKind, HTMLCanvasElement>,
  ): Promise<GpuRuntimeResult> {
    const start = performance.now();
    if (this.forced === 'canvas') return this.canvasResult(start);
    if (
      this.width !== width || this.height !== height || this.ratio !== ratio ||
      (this.active && this.active.renderer.failure())
    ) {
      if (this.active?.renderer.failure()) this.fallback = this.active.renderer.failure();
      this.destroyGpu();
      this.width = width;
      this.height = height;
      this.ratio = ratio;
    }

    const key = geometryKey(type, options);
    if (
      !this.active || this.active.geometryKey !== key ||
      !panFits(this.active, options, width, height)
    ) {
      await this.prepare(type, options, key, surfaces);
    }
    if (!this.active) return this.canvasResult(start);

    try {
      this.active.renderer.draw(options);
      return {
        kind: this.active.kind,
        tileCount: this.active.tileCount,
        renderTime: performance.now() - start,
        diagnostics: [...this.diagnostics],
        fallback: this.fallback,
      };
    } catch (error) {
      const message = `${this.active.kind} rendering failed: ${error instanceof Error ? error.message : String(error)}`;
      this.diagnostics.push(message);
      this.fallback = message;
      const failedKind = this.active.kind;
      this.destroyGpu();
      if (this.forced !== failedKind) {
        this.disabled.add(failedKind);
        return this.render(type, options, width, height, ratio, surfaces);
      }
      return this.canvasResult(start);
    }
  }

  private async prepare(
    type: TilingType,
    options: RenderOptions,
    key: string,
    surfaces: Record<GpuKind, HTMLCanvasElement>,
  ): Promise<void> {
    const width = this.width;
    const height = this.height;
    const scene = generateGeometry(type, options, width, height, width * 0.75, height * 0.75);
    const packed = packScene(scene, options);
    const candidates: GpuKind[] = (this.forced
      ? [this.forced as GpuKind]
      : ['webgpu', 'webgl2'] as GpuKind[]
    ).filter((kind) => !this.disabled.has(kind));
    this.destroyGpu();
    for (const kind of candidates) {
      const source = surfaces[kind];
      try {
        const renderer = kind === 'webgpu'
          ? await createWebGpuRenderer(source, packed, width, height, this.diagnostics, false)
          : createWebGl2Renderer(source, packed, width, height);
        this.active = {
          kind,
          canvas: source,
          renderer,
          geometryKey: key,
          panX: options.panX,
          panY: options.panY,
          tileCount: scene.length,
        };
        return;
      } catch (error) {
        const message = `${kind} initialization failed: ${error instanceof Error ? error.message : String(error)}`;
        this.diagnostics.push(message);
        this.fallback = message;
        this.disabled.add(kind);
      }
    }
  }

  private canvasResult(start: number): GpuRuntimeResult {
    return {
      kind: 'canvas',
      tileCount: 0,
      renderTime: performance.now() - start,
      diagnostics: [...this.diagnostics],
      fallback: this.fallback,
    };
  }

  private destroyGpu(): void {
    this.active?.renderer.destroy();
    this.active = null;
  }

  destroy(): void {
    this.destroyGpu();
  }
}
