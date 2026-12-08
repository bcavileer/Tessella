import {
  createWebGl2Renderer,
  createWebGpuRenderer,
  GpuRenderer,
  packScene,
  warmWebGpuRenderer,
} from '@/lib/gpu-renderer';
import { generateGeometry, RenderOptions, renderRotation } from '@/lib/tiling-algorithms';
import { TilingType } from '@/types/tiling';
import { geometryGenerationBounds } from '@/lib/tiling-algorithms';
import { planPenroseSubdivision } from '@/lib/tilings/penrose';
import { runPenroseCompute } from '@/lib/gpu-penrose-compute';

export type InteractiveRendererKind = 'webgpu' | 'webgl2' | 'canvas';
type GpuKind = Exclude<InteractiveRendererKind, 'canvas'>;
type WarmStatus = 'ready' | 'fallback' | 'stale';

export interface GpuRuntimeResult {
  kind: InteractiveRendererKind;
  tileCount: number;
  renderTime: number;
  prepared: boolean;
  stale: boolean;
  diagnostics: string[];
  fallback: string | null;
}

interface ActiveGpu {
  kind: GpuKind;
  canvas: HTMLCanvasElement;
  renderer: GpuRenderer;
  unsubscribeFailure: () => void;
  geometryKey: string;
  panX: number;
  panY: number;
  tileCount: number;
  computed: boolean;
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

const CAPABILITY_CACHE_KEY = 'tessella.gpu-capability.v1';
const CAPABILITY_CACHE_MAX_AGE = 7 * 24 * 60 * 60 * 1000;

function readPreferredRenderer(): GpuKind | null {
  try {
    const raw = localStorage.getItem(CAPABILITY_CACHE_KEY);
    if (!raw) return null;
    const cached = JSON.parse(raw) as {
      version?: number;
      userAgent?: string;
      renderer?: InteractiveRendererKind;
      savedAt?: number;
    };
    if (
      cached.version !== 1 ||
      cached.userAgent !== navigator.userAgent ||
      typeof cached.savedAt !== 'number' ||
      Date.now() - cached.savedAt > CAPABILITY_CACHE_MAX_AGE
    ) return null;
    return cached.renderer === 'webgpu' || cached.renderer === 'webgl2'
      ? cached.renderer
      : null;
  } catch {
    return null;
  }
}

function rememberPreferredRenderer(renderer: GpuKind): void {
  try {
    localStorage.setItem(CAPABILITY_CACHE_KEY, JSON.stringify({
      version: 1,
      userAgent: navigator.userAgent,
      renderer,
      savedAt: Date.now(),
    }));
  } catch {
    // Capability caching is an optimization and must not affect rendering.
  }
}

function forgetPreferredRenderer(): void {
  try {
    localStorage.removeItem(CAPABILITY_CACHE_KEY);
  } catch {
    // Capability caching is an optimization and must not affect rendering.
  }
}

export class InteractiveGpuRuntime {
  private active: ActiveGpu | null = null;
  private diagnostics: string[] = [];
  private fallback: string | null = null;
  private forced = requestedRenderer();
  private disabled = new Set<GpuKind>();
  private preferred = this.forced && this.forced !== 'canvas' ? this.forced : readPreferredRenderer();
  private width = 0;
  private height = 0;
  private ratio = 1;
  private preparation: Promise<void> | null = null;
  private preparationIdentity: string | null = null;
  private preparationGeneration = 0;
  private failureHandler: ((message: string) => void) | null = null;

  setFailureHandler(handler: ((message: string) => void) | null): void {
    this.failureHandler = handler;
  }

  fallbackReason(): string | null {
    return this.fallback;
  }

  canAttemptGpu(): boolean {
    if (this.forced === 'canvas') return false;
    if (this.forced) return !this.disabled.has(this.forced);
    return !this.disabled.has('webgpu') || !this.disabled.has('webgl2');
  }

  isReady(
    type: TilingType,
    options: RenderOptions,
    width: number,
    height: number,
    ratio: number,
  ): boolean {
    if (this.forced === 'canvas' || !this.active || this.width !== width ||
        this.height !== height || this.ratio !== ratio ||
        this.active.renderer.failure()) return false;
    return this.active.geometryKey === geometryKey(type, options) &&
      panFits(this.active, options, width, height);
  }

  async render(
    type: TilingType,
    options: RenderOptions,
    width: number,
    height: number,
    ratio: number,
    surfaces: Record<GpuKind, HTMLCanvasElement>,
  ): Promise<GpuRuntimeResult> {
    const start = performance.now();
    if (this.forced === 'canvas') return this.canvasResult(start, false);
    const prepared = !this.isReady(type, options, width, height, ratio);
    const warmStatus = await this.warm(type, options, width, height, ratio, surfaces);
    if (warmStatus === 'stale') return this.staleResult();
    if (!this.active) return this.canvasResult(start, prepared);

    try {
      const drawStart = performance.now();
      this.active.renderer.draw(options);
      return {
        kind: this.active.kind,
        tileCount: this.active.tileCount,
        renderTime: performance.now() - drawStart,
        prepared,
        stale: false,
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
        if (this.preferred === failedKind) {
          this.preferred = null;
          forgetPreferredRenderer();
        }
        return this.render(type, options, width, height, ratio, surfaces);
      }
      return this.canvasResult(start, true);
    }
  }

  async warm(
    type: TilingType,
    options: RenderOptions,
    width: number,
    height: number,
    ratio: number,
    surfaces: Record<GpuKind, HTMLCanvasElement>,
  ): Promise<WarmStatus> {
    if (!this.canAttemptGpu()) return 'fallback';
    this.updateViewport(width, height, ratio);
    if (this.isReady(type, options, width, height, ratio)) return 'ready';

    const key = geometryKey(type, options);
    const identity = JSON.stringify({ key, width, height, ratio });
    if (this.preparation && this.preparationIdentity === identity) {
      const generation = this.preparationGeneration;
      await this.preparation;
      return generation !== this.preparationGeneration
        ? 'stale'
        : this.isReady(type, options, width, height, ratio) ? 'ready' : 'fallback';
    }
    const generation = ++this.preparationGeneration;
    const preparation = this.prepare(
      type, options, key, width, height, surfaces, generation,
    );
    this.preparation = preparation;
    this.preparationIdentity = identity;
    try {
      await preparation;
      if (generation !== this.preparationGeneration) return 'stale';
      return this.isReady(type, options, width, height, ratio) ? 'ready' : 'fallback';
    } finally {
      if (this.preparation === preparation) {
        this.preparation = null;
        this.preparationIdentity = null;
      }
    }
  }

  private updateViewport(width: number, height: number, ratio: number): void {
    if (this.width === width && this.height === height && this.ratio === ratio &&
        !(this.active && this.active.renderer.failure())) return;
    if (this.active?.renderer.failure()) this.fallback = this.active.renderer.failure();
    this.destroyGpu();
    this.width = width;
    this.height = height;
    this.ratio = ratio;
  }

  private async prepare(
    type: TilingType,
    options: RenderOptions,
    key: string,
    width: number,
    height: number,
    surfaces: Record<GpuKind, HTMLCanvasElement>,
    generation: number,
  ): Promise<void> {
    const fallbackCandidates: GpuKind[] = this.preferred === 'webgl2'
      ? ['webgl2', 'webgpu']
      : ['webgpu', 'webgl2'];
    const candidates: GpuKind[] = (this.forced
      ? [this.forced as GpuKind]
      : fallbackCandidates
    ).filter((kind) => !this.disabled.has(kind));
    if (candidates[0] === 'webgpu') {
      void warmWebGpuRenderer(false).catch(() => undefined);
    }
    let scene: ReturnType<typeof generateGeometry> | null = null;
    let packed: ReturnType<typeof packScene> | null = null;
    const prepareCpuGeometry = () => {
      scene ??= generateGeometry(type, options, width, height, width * 0.75, height * 0.75);
      packed ??= packScene(scene, options);
      return { scene, packed };
    };
    if (generation !== this.preparationGeneration) return;
    if (this.active && !this.active.computed && candidates.includes(this.active.kind)) {
      const cpu = prepareCpuGeometry();
      this.active.renderer.updateScene(cpu.packed);
      this.active.geometryKey = key;
      this.active.panX = options.panX;
      this.active.panY = options.panY;
      this.active.tileCount = cpu.scene.length;
      this.preferred = this.active.kind;
      rememberPreferredRenderer(this.active.kind);
      return;
    }
    this.destroyGpu();
    for (const kind of candidates) {
      const source = surfaces[kind];
      try {
        let renderer: GpuRenderer;
        let computeTileCount: number | null = null;
        let computeResult: Awaited<ReturnType<typeof runPenroseCompute>> | null = null;
        const penroseVariant = type === 'penrose' && options.patternParams?.penroseType !== 'P1'
          ? (options.patternParams?.penroseType === 'P2' ? 'P2' : 'P3')
          : null;
        if (kind === 'webgpu' && penroseVariant) {
          const bounds = geometryGenerationBounds(type, options, width, height, width * 0.75, height * 0.75);
          const plan = planPenroseSubdivision(
            bounds, options.tileSize, options.patternParams ?? {}, penroseVariant,
          );
          computeResult = await runPenroseCompute(
            plan, penroseVariant, source, this.forced === 'webgpu', false,
          );
          renderer = computeResult.renderer;
          computeTileCount = Math.ceil(computeResult.halfTileCount / 2);
        } else {
          const cpu = prepareCpuGeometry();
          renderer = kind === 'webgpu'
            ? await createWebGpuRenderer(source, cpu.packed, width, height, this.diagnostics, false)
            : createWebGl2Renderer(source, cpu.packed, width, height);
        }
        if (generation !== this.preparationGeneration) {
          renderer.destroy();
          return;
        }
        const active: ActiveGpu = {
          kind,
          canvas: source,
          renderer,
          unsubscribeFailure: () => undefined,
          geometryKey: key,
          panX: options.panX,
          panY: options.panY,
          tileCount: computeTileCount ?? scene!.length,
          computed: Boolean(computeResult),
        };
        active.unsubscribeFailure = renderer.subscribeFailure((message) => {
          if (this.active !== active) return;
          this.diagnostics.push(message);
          this.fallback = message;
          this.disabled.add(active.kind);
          if (this.preferred === active.kind) {
            this.preferred = null;
            forgetPreferredRenderer();
          }
          this.destroyGpu();
          this.failureHandler?.(message);
        });
        this.active = active;
        this.preferred = kind;
        rememberPreferredRenderer(kind);
        return;
      } catch (error) {
        if (generation !== this.preparationGeneration) return;
        const message = `${kind} initialization failed: ${error instanceof Error ? error.message : String(error)}`;
        this.diagnostics.push(message);
        this.fallback = message;
        this.disabled.add(kind);
        if (this.preferred === kind) {
          this.preferred = null;
          forgetPreferredRenderer();
        }
      }
    }
  }

  private canvasResult(start: number, prepared: boolean): GpuRuntimeResult {
    return {
      kind: 'canvas',
      tileCount: 0,
      renderTime: performance.now() - start,
      prepared,
      stale: false,
      diagnostics: [...this.diagnostics],
      fallback: this.fallback,
    };
  }

  private staleResult(): GpuRuntimeResult {
    return {
      kind: 'canvas',
      tileCount: 0,
      renderTime: 0,
      prepared: false,
      stale: true,
      diagnostics: [...this.diagnostics],
      fallback: this.fallback,
    };
  }

  private destroyGpu(): void {
    this.active?.unsubscribeFailure();
    this.active?.renderer.destroy();
    this.active = null;
  }

  destroy(): void {
    this.preparationGeneration++;
    this.destroyGpu();
  }
}
