import {
  createWebGl2Renderer,
  createWebGpuRenderer,
  GpuEnvironment,
  GpuRenderer,
  PackedScene,
  packedSceneBytes,
  packScene,
  warmWebGpuRenderer,
} from '@/lib/gpu-renderer';
import { containsGeometryBounds, generateGeometry, geometryDetailBounds, geometryDetailSize, geometryVisibleBounds, RenderOptions } from '@/lib/tiling-algorithms';
import { TilingType } from '@/types/tiling';
import { geometryGenerationBounds } from '@/lib/tiling-algorithms';
import { planPenroseSubdivision } from '@/lib/tilings/penrose';
import { p1SeedSteps } from '@/lib/tilings/penrose-p1';
import { runPenroseCompute } from '@/lib/gpu-penrose-compute';
import { Bounds } from '@/lib/tilings/geometry';
import { performanceCapture } from './performance-capture';
import { gpuExperiments } from './gpu-experiments';

export type InteractiveRendererKind = 'webgpu' | 'webgl2' | 'canvas';
export type RendererSelection = InteractiveRendererKind | 'auto';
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
  rendererDetail: string | null;
  submissionStart?: number;
}

interface ActiveGpu {
  kind: GpuKind;
  canvas: HTMLCanvasElement;
  renderer: GpuRenderer;
  unsubscribeFailure: () => void;
  geometryKey: string;
  geometryBounds: Bounds;
  panX: number;
  panY: number;
  tileCount: number;
  computed: boolean;
  rendererDetail: string | null;
}

const RENDERER_PREFERENCE_KEY = 'tessella.renderer.v1';

export function readRendererSelection(): RendererSelection {
  try {
    const saved = localStorage.getItem(RENDERER_PREFERENCE_KEY);
    return saved === 'webgpu' || saved === 'webgl2' || saved === 'canvas' ? saved : 'auto';
  } catch {
    return 'auto';
  }
}

export function rememberRendererSelection(selection: RendererSelection): void {
  try {
    if (selection === 'auto') localStorage.removeItem(RENDERER_PREFERENCE_KEY);
    else localStorage.setItem(RENDERER_PREFERENCE_KEY, selection);
  } catch {
    // The saved renderer is an optional preference and must not affect rendering.
  }
}

function recordCoverage(generation: number, tiles: number, visibleTiles: number): void {
  performanceCapture.event('geometry-coverage', {
    detail: { generation, tiles, visibleTiles, visibleFraction: tiles ? visibleTiles / tiles : 0 },
  });
}

function geometryKey(type: TilingType, options: RenderOptions, width: number, height: number): string {
  return JSON.stringify({
    type,
    detailSize: geometryDetailSize(type, options, width, height),
    p1Seed: type === 'penrose' && options.patternParams?.penroseType === 'P1'
      ? p1SeedSteps(geometryDetailBounds(type, options, width, height), geometryDetailSize(type, options, width, height))
      : undefined,
    tileSize: options.tileSize,
    rotation: options.rotation,
    rotationCenter: options.rotationCenter,
    colorScheme: options.colorScheme,
    customPalette: options.customPalette,
    patternParams: options.patternParams,
    motion: { rotate: options.motion?.rotate ?? false, colors: options.motion?.colors ?? 'off' },
    renderStyle: {
      groutWidth: options.renderStyle.groutWidth,
      gridVisible: options.renderStyle.gridVisible,
    },
  });
}

function viewBounds(type: TilingType, options: RenderOptions, width: number, height: number): Bounds {
  const pad = options.renderStyle.gridVisible ? options.renderStyle.gridWidth + 4 : 2;
  return geometryVisibleBounds(type, options, width, height, pad, pad);
}

export class InteractiveGpuRuntime {
  private active: ActiveGpu | null = null;
  private diagnostics: string[] = [];
  private fallback: string | null = null;
  private forced: InteractiveRendererKind | null;
  private disabled = new Set<GpuKind>();
  private width = 0;
  private height = 0;
  private ratio = 1;
  private preparation: Promise<void> | null = null;
  private preparationIdentity: string | null = null;
  private preparationKey: string | null = null;
  private preparationBounds: Bounds | null = null;
  private preparationGeneration = 0;
  private geometryWorkers = new Set<() => void>();
  private failureHandler: ((message: string) => void) | null = null;

  constructor(selection: RendererSelection = readRendererSelection()) {
    this.forced = selection === 'auto' ? null : selection;
  }

  setRendererSelection(selection: RendererSelection): boolean {
    const forced = selection === 'auto' ? null : selection;
    if (forced === this.forced) return false;
    this.preparationGeneration++;
    this.cancelGeometryWorkers();
    this.forced = forced;
    this.disabled.clear();
    this.fallback = null;
    this.destroyGpu('renderer-selection');
    return true;
  }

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

  hasActiveGpu(): boolean {
    return this.active !== null;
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
    if (this.active.geometryKey !== geometryKey(type, options, width, height)) return false;
    return containsGeometryBounds(this.active.geometryBounds, viewBounds(type, options, width, height));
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
    const active = this.active;
    const backgroundGeometry = options.rotationCenter === 'pattern' && options.motion?.rotate &&
      active && !active.computed && active.geometryKey === geometryKey(type, options, width, height) &&
      !(type === 'penrose' && options.patternParams?.penroseType === 'P1') &&
      containsGeometryBounds(active.geometryBounds, viewBounds(type, options, width, height)) &&
      this.width === width && this.height === height && this.ratio === ratio && !active.renderer.failure();
    if (backgroundGeometry) {
      const upcoming = geometryVisibleBounds(type, options, width, height, width * 0.25, height * 0.25);
      if (!this.preparation && !containsGeometryBounds(active.geometryBounds, upcoming)) {
        void this.warm(type, options, width, height, ratio, surfaces, true).catch((error) => {
          if (this.active !== active) return;
          const message = error instanceof Error ? error.message : String(error);
          this.diagnostics.push(message);
          this.fallback = message;
          this.disabled.add(active.kind);
          this.destroyGpu('rebuild-failure', message);
          this.failureHandler?.(message);
        });
      }
    }
    const warmStatus = backgroundGeometry
      ? 'ready'
      : await this.warm(type, options, width, height, ratio, surfaces);
    if (warmStatus === 'stale') return this.staleResult();
    if (!this.active) return this.canvasResult(start, prepared);

    try {
      const drawStart = performance.now();
      this.active.renderer.draw(options);
      return {
        kind: this.active.kind,
        tileCount: this.active.tileCount,
        renderTime: performance.now() - drawStart,
        submissionStart: drawStart,
        prepared: backgroundGeometry ? false : prepared,
        stale: false,
        diagnostics: [...this.diagnostics],
        fallback: this.fallback,
        rendererDetail: this.active.rendererDetail,
      };
    } catch (error) {
      const message = `${this.active.kind} rendering failed: ${error instanceof Error ? error.message : String(error)}`;
      this.diagnostics.push(message);
      this.fallback = message;
      const failedKind = this.active.kind;
      this.destroyGpu('render-failure', message);
      if (this.forced !== failedKind) {
        this.disabled.add(failedKind);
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
    prefetch = false,
  ): Promise<WarmStatus> {
    if (!this.canAttemptGpu()) return 'fallback';
    this.updateViewport(width, height, ratio);
    if (!prefetch && this.isReady(type, options, width, height, ratio)) return 'ready';

    const key = geometryKey(type, options, width, height);
    const bounds = geometryVisibleBounds(type, options, width, height, width * 0.75, height * 0.75);
    const identity = JSON.stringify({ key, bounds, width, height, ratio });
    if (this.preparation && (this.preparationIdentity === identity ||
        (this.preparationKey === key && this.preparationBounds &&
          containsGeometryBounds(this.preparationBounds, viewBounds(type, options, width, height))))) {
      const generation = this.preparationGeneration;
      await this.preparation;
      return generation !== this.preparationGeneration
        ? 'stale'
        : this.isReady(type, options, width, height, ratio) ? 'ready' : 'fallback';
    }
    const generation = ++this.preparationGeneration;
    this.cancelGeometryWorkers();
    const captureSession = performanceCapture.recordingSession();
    performanceCapture.event('rebuild-start', { detail: { generation, prefetch, tiling: type } });
    const preparation = this.prepare(
      type, options, key, width, height, surfaces, generation,
    );
    this.preparation = preparation;
    this.preparationIdentity = identity;
    this.preparationKey = key;
    this.preparationBounds = bounds;
    try {
      await preparation;
      const status = generation !== this.preparationGeneration
        ? 'stale'
        : this.isReady(type, options, width, height, ratio) ? 'ready' : 'fallback';
      if (captureSession !== null && captureSession === performanceCapture.recordingSession()) {
        performanceCapture.event('rebuild-finish', { detail: { generation, status } });
      }
      return status;
    } catch (error) {
      if (captureSession !== null && captureSession === performanceCapture.recordingSession()) {
        performanceCapture.event('rebuild-finish', {
          detail: { generation, status: 'failed', message: error instanceof Error ? error.message : String(error) },
        });
      }
      throw error;
    } finally {
      if (this.preparation === preparation) {
        this.preparation = null;
        this.preparationIdentity = null;
        this.preparationKey = null;
        this.preparationBounds = null;
      }
    }
  }

  private updateViewport(width: number, height: number, ratio: number): void {
    if (this.width === width && this.height === height && this.ratio === ratio &&
        !(this.active && this.active.renderer.failure())) return;
    const failure = this.active?.renderer.failure() ?? null;
    if (failure) this.fallback = failure;
    this.destroyGpu(failure ? 'gpu-failure' : 'viewport-change', failure, {
      fromWidth: this.width, fromHeight: this.height, fromRatio: this.ratio,
      toWidth: width, toHeight: height, toRatio: ratio,
    });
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
    const fallbackCandidates: GpuKind[] = ['webgpu', 'webgl2'];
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
    let startupGeometry: Promise<{ packed: PackedScene; tileCount: number } | null> | null = null;
    // A broken worker still falls back to main-thread generation, with diagnostics.
    const prepareStartupGeometry = () => startupGeometry ??= this.prepareGeometryInWorker(
      type, options, width, height, generation,
    ).catch((error) => {
      if (this.active) throw error;
      this.diagnostics.push(error instanceof Error ? error.message : String(error));
      const cpu = prepareCpuGeometry();
      return { packed: cpu.packed, tileCount: cpu.scene.length };
    });
    if (generation !== this.preparationGeneration) return;
    if (this.active && !this.active.computed && candidates.includes(this.active.kind)) {
      const active = this.active;
      const cpu = await prepareStartupGeometry();
      if (!cpu || generation !== this.preparationGeneration || this.active !== active) return;
      const installStart = performanceCapture.isRecording() ? performance.now() : null;
      active.renderer.updateScene(cpu.packed);
      if (installStart !== null) performanceCapture.event('geometry-install', {
        durationMs: performance.now() - installStart, detail: { generation, bytes: packedSceneBytes(cpu.packed), renderer: active.kind },
      }, performance.timeOrigin + installStart);
      active.geometryKey = key;
      active.geometryBounds = geometryVisibleBounds(type, options, width, height, width * 0.75, height * 0.75);
      active.panX = options.panX;
      active.panY = options.panY;
      active.tileCount = cpu.tileCount;
      return;
    }
    const previous = this.active;
    for (const kind of candidates) {
      const source = surfaces[kind];
      const captureSession = performanceCapture.recordingSession();
      const initializationStart = captureSession === null ? null : performance.now();
      try {
        let renderer: GpuRenderer & { environment?: Partial<GpuEnvironment> };
        let tileCount = -1;
        let computeResult: Awaited<ReturnType<typeof runPenroseCompute>> | null = null;
        const penroseVariant = type === 'penrose' && options.patternParams?.penroseType !== 'P1'
          ? (options.patternParams?.penroseType === 'P2' ? 'P2' : 'P3')
          : null;
        if (kind === 'webgpu' && penroseVariant) {
          const bounds = geometryGenerationBounds(type, options, width, height, width * 0.75, height * 0.75);
          const detail = geometryDetailBounds(type, options, width, height);
          const plan = planPenroseSubdivision(
            bounds, options.tileSize, options.patternParams ?? {}, penroseVariant,
            (detail.maxX - detail.minX) * (detail.maxY - detail.minY),
          );
          computeResult = await runPenroseCompute(
            plan, penroseVariant, source, this.forced === 'webgpu', false,
          );
          renderer = computeResult.renderer;
        } else {
          const cpu = await prepareStartupGeometry();
          if (!cpu || generation !== this.preparationGeneration) return;
          tileCount = cpu.tileCount;
          renderer = kind === 'webgpu'
            ? await createWebGpuRenderer(source, cpu.packed, width, height, this.diagnostics, false)
            : createWebGl2Renderer(source, cpu.packed, width, height);
        }
        if (initializationStart !== null && captureSession === performanceCapture.recordingSession()) {
          performanceCapture.event('renderer-initialization', {
            durationMs: performance.now() - initializationStart,
            detail: { renderer: kind, outcome: 'ready' },
          }, performance.timeOrigin + initializationStart);
        }
        if (generation !== this.preparationGeneration) {
          renderer.destroy();
          return;
        }
        const environment = renderer.environment ?? {};
        const rendererDetail = kind === 'webgl2'
          ? environment.webgl2Renderer || environment.webgl2Vendor || 'WebGL2 adapter'
          : computeResult?.rendererDetail
            || environment.webgpuDescription
            || environment.webgpuArchitecture
            || environment.webgpuVendor
            || 'WebGPU adapter (details unavailable)';
        const active: ActiveGpu = {
          kind,
          canvas: source,
          renderer,
          unsubscribeFailure: () => undefined,
          geometryKey: key,
          geometryBounds: geometryVisibleBounds(type, options, width, height, width * 0.75, height * 0.75),
          panX: options.panX,
          panY: options.panY,
          tileCount,
          computed: Boolean(computeResult),
          rendererDetail,
        };
        active.unsubscribeFailure = renderer.subscribeFailure((message) => {
          if (this.active !== active) return;
          this.diagnostics.push(message);
          this.fallback = message;
          this.disabled.add(active.kind);
          this.destroyGpu('gpu-failure', message);
          this.failureHandler?.(message);
        });
        previous?.unsubscribeFailure();
        previous?.renderer.destroy();
        this.active = active;
        return;
      } catch (error) {
        if (initializationStart !== null && captureSession === performanceCapture.recordingSession()) {
          performanceCapture.event('renderer-initialization', {
            durationMs: performance.now() - initializationStart,
            detail: { renderer: kind, outcome: 'failed', message: error instanceof Error ? error.message : String(error) },
          }, performance.timeOrigin + initializationStart);
        }
        if (generation !== this.preparationGeneration) return;
        const message = `${kind} initialization failed: ${error instanceof Error ? error.message : String(error)}`;
        this.diagnostics.push(message);
        this.fallback = message;
        this.disabled.add(kind);
      }
    }
    if (this.active === previous) this.destroyGpu('full-rebuild-failure');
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
      rendererDetail: null,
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
      rendererDetail: null,
    };
  }

  private prepareGeometryInWorker(
    type: TilingType, options: RenderOptions, width: number, height: number, generation: number,
  ): Promise<{ packed: PackedScene; tileCount: number } | null> {
    return new Promise((resolve, reject) => {
      const worker = new Worker(new URL('./gpu-geometry-worker.ts', import.meta.url), { type: 'module' });
      const session = performanceCapture.recordingSession();
      const measure = session !== null;
      const requestedEpoch = measure ? performance.timeOrigin + performance.now() : 0;
      if (measure) performanceCapture.event('worker-start', { detail: { generation } }, requestedEpoch);
      const finish = () => {
        this.geometryWorkers.delete(cancel);
        worker.terminate();
      };
      const cancel = () => {
        if (measure && session === performanceCapture.recordingSession()) performanceCapture.event('worker-cancelled', { detail: { generation } });
        finish();
        resolve(null);
      };
      this.geometryWorkers.add(cancel);
      worker.onmessage = (event: MessageEvent<{
        packed: PackedScene; tileCount: number;
        timings: {
          generationEpoch: number; generationMs: number; packingEpoch: number; packingMs: number;
          visibleTiles: number; sentEpoch: number;
        } | null;
      }>) => {
        const { timings, tileCount, packed } = event.data;
        if (timings && session === performanceCapture.recordingSession()) {
          performanceCapture.event('geometry-generation', {
            durationMs: timings.generationMs, detail: { generation, thread: 'worker', scope: 'scene preparation', tiling: type, tiles: tileCount },
          }, timings.generationEpoch);
          performanceCapture.event('geometry-packing', {
            durationMs: timings.packingMs, detail: {
              generation, thread: 'worker', tiles: tileCount, bytes: packedSceneBytes(packed),
              triangleVertices: packed.triangleVertexCount, gridEdges: packed.edgeCount,
              gridDedup: gpuExperiments.gridDedup ? 1 : 0,
            },
          }, timings.packingEpoch);
          recordCoverage(generation, tileCount, timings.visibleTiles);
          performanceCapture.event('worker-transfer', {
            durationMs: Math.max(0, performance.timeOrigin + performance.now() - timings.sentEpoch),
            detail: { generation, bytes: packedSceneBytes(packed) },
          }, timings.sentEpoch);
        }
        finish();
        resolve(event.data);
      };
      worker.onerror = (event) => {
        if (measure && session === performanceCapture.recordingSession()) {
          performanceCapture.event('worker-error', { detail: { generation, message: event.message } });
        }
        finish();
        reject(new Error(`GPU geometry preparation failed: ${event.message}`));
      };
      worker.onmessageerror = () => {
        if (measure && session === performanceCapture.recordingSession()) {
          performanceCapture.event('worker-error', { detail: { generation, message: 'Unreadable worker message' } });
        }
        finish();
        reject(new Error('GPU geometry preparation returned an unreadable message.'));
      };
      try {
        worker.postMessage({ type, options, width, height, measure, gridDedup: gpuExperiments.gridDedup });
      } catch (error) {
        finish();
        reject(error);
      }
    });
  }

  private cancelGeometryWorkers(): void {
    this.geometryWorkers.forEach((cancel) => cancel());
  }

  private destroyGpu(reason: string, message: string | null = null, extra: Record<string, number> = {}): void {
    if (this.active && performanceCapture.isRecording()) {
      performanceCapture.event('gpu-teardown', {
        detail: { reason, renderer: this.active.kind, tiles: this.active.tileCount, message, ...extra },
      });
    }
    this.active?.unsubscribeFailure();
    this.active?.renderer.destroy();
    this.active = null;
  }

  destroy(): void {
    this.preparationGeneration++;
    this.cancelGeometryWorkers();
    this.destroyGpu('unmount');
  }
}
