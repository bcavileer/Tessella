import { createWebGl2Renderer } from './webgl';
import { createWebGpuRenderer, createWebGpuPeriodicRenderer, createWebGpuGeneralPeriodicRenderer, warmWebGpuRenderer } from './webgpu';
import { packedSceneBytes, packScene } from './packing';
import type { GpuEnvironment, GpuRenderer, PackedScene } from './types';
import { containsGeometryBounds, generateFlatGeometryAsync, geometryDetailBounds, geometryDetailSize, geometryFrameBounds, geometryVisibleBounds, SceneGeometry, withAdaptivePeriodicPadding } from '@/tilings/scene/visible-geometry';
import { RenderOptions } from '@/tilings/scene/state';
import { TilingType } from '@/tilings/generate/types';
import { p1SeedSteps } from '@/tilings/generate/penrose-planning';
import { Bounds } from '@/tilings/generate/polygon';
import { performanceCapture } from '../performance-capture';
import { gpuExperiments } from './experiments';
import { decodeGeometryAsync, TransferredGeometry } from './geometry-transfer';
import { hexWindow, loadPeriodicShaderAssets, periodicShaderSupported } from './periodic/wgsl';
import { generalPeriodicWindow, loadGeneralPeriodicAssets } from './periodic/general-wgsl';
import type { PeriodicTiling } from '@/tilings/generate/boundary';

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
  scene?: SceneGeometry[];
  pixels?: Uint8ClampedArray;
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
  scene: SceneGeometry[] | null;
  rendererDetail: string | null;
  periodic?: boolean;
}

interface PreparedGeometry {
  packed: PackedScene | null;
  tileCount: number;
  scene: SceneGeometry[] | null;
  padX: number;
  padY: number;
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
  return isPenroseP23(type, options)
    ? geometryFrameBounds(options, width, height, pad, pad)
    : geometryVisibleBounds(type, options, width, height, pad, pad);
}

function isPenroseP23(type: TilingType, options: RenderOptions): boolean {
  return type === 'penrose' && options.patternParams?.penroseType !== 'P1';
}

function isPeriodicTiling(type: TilingType): type is PeriodicTiling {
  return type !== 'penrose' && type !== 'ammann-beenker';
}

function geometryPadding(type: TilingType, options: RenderOptions, width: number, height: number): [number, number] {
  if (isPenroseP23(type, options)) {
    const pad = options.renderStyle.gridVisible ? options.renderStyle.gridWidth + 4 : 2;
    return [pad, pad];
  }
  return [width * 0.75, height * 0.75];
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
  private idleGeometryWorker: Worker | null = null;
  private lastPenroseScene: { identity: string; scene: SceneGeometry[] } | null = null;
  private lastGeometryBuildMs: number | null = null;
  private failureHandler: ((message: string) => void) | null = null;
  private periodicFailed = false;

  constructor(selection: RendererSelection = readRendererSelection()) {
    this.forced = selection === 'auto' ? null : selection;
  }

  setRendererSelection(selection: RendererSelection): boolean {
    const forced = selection === 'auto' ? null : selection;
    if (forced === this.forced) return false;
    this.preparationGeneration++;
    this.cancelGeometryWorkers();
    this.idleGeometryWorker?.terminate();
    this.idleGeometryWorker = null;
    this.forced = forced;
    this.disabled.clear();
    this.periodicFailed = false;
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
    if (this.active.periodic && (!isPeriodicTiling(type) || !periodicShaderSupported(options))) return false;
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
      !isPenroseP23(type, options) &&
      active && active.geometryKey === geometryKey(type, options, width, height) &&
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

    const drawActive = this.active;
    const drawGeneration = this.preparationGeneration;
    try {
      const drawStart = performance.now();
      const composite = isPenroseP23(type, options);
      const drawOptions = composite
        ? { ...options, renderStyle: { ...options.renderStyle, gridVisible: false } }
        : options;
      drawActive.renderer.draw(drawOptions, composite);
      const pixels = composite ? await drawActive.renderer.capture() : null;
      if (drawGeneration !== this.preparationGeneration || this.active !== drawActive) return this.staleResult();
      if (composite && (!pixels || !drawActive.scene)) {
        throw new Error('GPU fill capture or P2/P3 scene is unavailable.');
      }
      if (drawActive.periodic) this.fallback = null;
      return {
        kind: drawActive.kind,
        tileCount: drawActive.tileCount,
        renderTime: performance.now() - drawStart,
        submissionStart: drawStart,
        prepared: backgroundGeometry ? false : prepared,
        stale: false,
        diagnostics: [...this.diagnostics],
        fallback: this.fallback,
        rendererDetail: drawActive.rendererDetail,
        ...(pixels && drawActive.scene ? { pixels, scene: drawActive.scene } : {}),
      };
    } catch (error) {
      if (drawGeneration !== this.preparationGeneration || this.active !== drawActive) return this.staleResult();
      const message = `${drawActive.kind} rendering failed: ${error instanceof Error ? error.message : String(error)}`;
      this.diagnostics.push(message);
      this.fallback = message;
      const failedKind = drawActive.kind;
      this.destroyGpu('render-failure', message);
      if (drawActive.periodic) {
        this.periodicFailed = true;
        return this.render(type, options, width, height, ratio, surfaces);
      }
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
    const [padX, padY] = geometryPadding(type, options, width, height);
    const bounds = geometryVisibleBounds(type, options, width, height, padX, padY);
    const identity = JSON.stringify({ key, bounds, width, height, ratio });
    if (this.preparation && (this.preparationIdentity === identity ||
        (this.preparationKey === key && this.preparationBounds &&
          containsGeometryBounds(this.preparationBounds, viewBounds(type, options, width, height))))) {
      const generation = this.preparationGeneration;
      await this.preparation;
      if (generation !== this.preparationGeneration) return 'stale';
      if (this.isReady(type, options, width, height, ratio)) return 'ready';
      if (!this.active) return 'fallback';
      return this.warm(type, options, width, height, ratio, surfaces, prefetch);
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
    if (gpuExperiments.periodicWgsl && isPeriodicTiling(type) && candidates[0] === 'webgpu' &&
        !periodicShaderSupported(options)) {
      this.fallback = 'Periodic shader does not support this color or grid mode.';
      this.diagnostics.push(this.fallback);
    }
    if (gpuExperiments.periodicWgsl && !this.periodicFailed && isPeriodicTiling(type) &&
        candidates[0] === 'webgpu' && periodicShaderSupported(options)) {
      try {
        const prepared = type === 'hexagonal'
          ? await (async () => {
            const assets = await loadPeriodicShaderAssets();
            const window = hexWindow(options, width, height, assets.metadata);
            if (!window || generation !== this.preparationGeneration) return null;
            const renderer = await createWebGpuPeriodicRenderer(
              surfaces.webgpu, window, assets, width, height, this.diagnostics, this.forced === 'webgpu',
            );
            return { renderer, bounds: window.bounds };
          })()
          : await (async () => {
            const assets = await loadGeneralPeriodicAssets(type, options);
            const window = generalPeriodicWindow(type, options, width, height, assets.metadata);
            if (!window || generation !== this.preparationGeneration) return null;
            const renderer = await createWebGpuGeneralPeriodicRenderer(
              surfaces.webgpu, type, window, assets, width, height, this.diagnostics, this.forced === 'webgpu',
            );
            return { renderer, bounds: window.bounds };
          })();
        if (generation !== this.preparationGeneration) {
          prepared?.renderer.destroy();
          return;
        }
        if (!prepared) {
          this.fallback = 'Periodic shader is outside its supported precision, grid, or cell range.';
          this.diagnostics.push(this.fallback);
        } else {
          const { renderer } = prepared;
          const previous = this.active;
          const active: ActiveGpu = {
            kind: 'webgpu', canvas: surfaces.webgpu, renderer, unsubscribeFailure: () => undefined,
            geometryKey: key, geometryBounds: prepared.bounds, panX: options.panX, panY: options.panY,
            tileCount: -1, scene: null,
            rendererDetail: 'Lean-generated periodic WGSL', periodic: true,
          };
          active.unsubscribeFailure = renderer.subscribeFailure((message) => {
            if (this.active !== active) return;
            this.diagnostics.push(message);
            this.fallback = message;
            this.periodicFailed = true;
            this.disabled.add('webgpu');
            this.destroyGpu('gpu-failure', message);
            this.failureHandler?.(message);
          });
          previous?.unsubscribeFailure();
          previous?.renderer.destroy();
          this.active = active;
          return;
        }
      } catch (error) {
        if (generation !== this.preparationGeneration) return;
        const message = `Periodic shader unavailable: ${error instanceof Error ? error.message : String(error)}`;
        this.diagnostics.push(message);
        this.fallback = message;
      }
    }
    if (this.active?.periodic) this.destroyGpu('periodic-fallback');
    if (candidates[0] === 'webgpu') void warmWebGpuRenderer(false).catch(() => undefined);
    const prepareCpuGeometry = async () => {
      const [padX, padY] = geometryPadding(type, options, width, height);
      const generated = await withAdaptivePeriodicPadding(type, options, padX, padY,
        (x, y) => generateFlatGeometryAsync(type, options, width, height, x, y));
      return { tileCount: generated.value.length, packed: packScene(generated.value, options),
        scene: null, padX: generated.padX, padY: generated.padY };
    };
    let startupGeometry: Promise<PreparedGeometry | null> | null = null;
    // A broken worker still falls back to main-thread generation, with diagnostics.
    const prepareStartupGeometry = () => startupGeometry ??= this.prepareGeometryInWorker(
      type, options, width, height, generation, isPenroseP23(type, options),
    ).catch(async (error) => {
      if (this.active || isPenroseP23(type, options)) throw error;
      this.diagnostics.push(error instanceof Error ? error.message : String(error));
      return prepareCpuGeometry();
    });
    if (generation !== this.preparationGeneration) return;
    if (this.active && candidates.includes(this.active.kind) && !isPenroseP23(type, options)) {
      const active = this.active;
      const cpu = await prepareStartupGeometry();
      if (!cpu || generation !== this.preparationGeneration || this.active !== active) return;
      if (!cpu.packed) throw new Error('GPU geometry packing is unavailable.');
      const installStart = performanceCapture.isRecording() ? performance.now() : null;
      active.renderer.updateScene(cpu.packed);
      if (installStart !== null) performanceCapture.event('geometry-install', {
        durationMs: performance.now() - installStart, detail: { generation, bytes: packedSceneBytes(cpu.packed), renderer: active.kind },
      }, performance.timeOrigin + installStart);
      active.geometryKey = key;
      active.geometryBounds = geometryVisibleBounds(type, options, width, height, cpu.padX, cpu.padY);
      active.panX = options.panX;
      active.panY = options.panY;
      active.tileCount = cpu.tileCount;
      active.scene = cpu.scene;
      return;
    }
    const previous = this.active;
    if (isPenroseP23(type, options)) await prepareStartupGeometry();
    for (const kind of candidates) {
      const source = surfaces[kind];
      const captureSession = performanceCapture.recordingSession();
      const initializationStart = captureSession === null ? null : performance.now();
      try {
        let renderer: GpuRenderer & { environment?: Partial<GpuEnvironment> };
        const cpu = await prepareStartupGeometry();
        if (!cpu || generation !== this.preparationGeneration) return;
        if (!cpu.packed) throw new Error('GPU geometry packing is unavailable.');
        const tileCount = cpu.tileCount;
        renderer = kind === 'webgpu'
          ? await createWebGpuRenderer(source, cpu.packed, width, height, this.diagnostics,
            this.forced === 'webgpu' && isPenroseP23(type, options), isPenroseP23(type, options))
          : createWebGl2Renderer(source, cpu.packed, width, height);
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
          : environment.webgpuDescription
            || environment.webgpuArchitecture
            || environment.webgpuVendor
            || 'WebGPU adapter (details unavailable)';
        const active: ActiveGpu = {
          kind,
          canvas: source,
          renderer,
          unsubscribeFailure: () => undefined,
          geometryKey: key,
          geometryBounds: geometryVisibleBounds(type, options, width, height, cpu.padX, cpu.padY),
          panX: options.panX,
          panY: options.panY,
          tileCount,
          scene: cpu.scene,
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
    includeScene = false, sceneOnly = false,
  ): Promise<PreparedGeometry | null> {
    return new Promise((resolve, reject) => {
      const worker = this.idleGeometryWorker ?? new Worker(new URL('./geometry-worker.ts', import.meta.url), { type: 'module' });
      this.idleGeometryWorker = null;
      const session = performanceCapture.recordingSession();
      const requestStart = performance.now();
      const measure = session !== null;
      const requestedEpoch = measure ? performance.timeOrigin + performance.now() : 0;
      if (measure) performanceCapture.event('worker-start', { detail: { generation } }, requestedEpoch);
      let finished = false;
      const finish = (reuse: boolean) => {
        if (finished) return;
        finished = true;
        this.geometryWorkers.delete(cancel);
        worker.onmessage = null;
        worker.onerror = null;
        worker.onmessageerror = null;
        if (reuse) this.idleGeometryWorker = worker;
        else worker.terminate();
      };
      const cancel = () => {
        if (measure && session === performanceCapture.recordingSession()) performanceCapture.event('worker-cancelled', { detail: { generation } });
        finish(false);
        resolve(null);
      };
      this.geometryWorkers.add(cancel);
      worker.onmessage = async (event: MessageEvent<{
        packed: PackedScene | null; tileCount: number; geometry?: TransferredGeometry | null;
        error?: string; padX: number; padY: number;
        timings: {
          generationEpoch: number; generationMs: number; packingEpoch: number; packingMs: number;
          visibleTiles: number; sentEpoch: number;
        } | null;
      }>) => {
        if (event.data.error) {
          finish(false);
          reject(new Error(`GPU geometry preparation failed: ${event.data.error}`));
          return;
        }
        const { timings, tileCount, packed } = event.data;
        const receiptMs = performance.now() - requestStart;
        if (timings && packed && session === performanceCapture.recordingSession()) {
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
        try {
          const scene = includeScene && event.data.geometry
            ? await decodeGeometryAsync(event.data.geometry, () => !finished)
            : null;
          if (finished) return;
          if (includeScene && (!scene || scene.length !== tileCount)) {
            throw new Error('GPU geometry preparation returned invalid scene data.');
          }
          if (scene && isPenroseP23(type, options)) {
            this.lastPenroseScene = { identity: JSON.stringify({ type, options, width, height }), scene };
            this.lastGeometryBuildMs = receiptMs;
          }
          finish(true);
          resolve({ packed, tileCount, scene, padX: event.data.padX, padY: event.data.padY });
        } catch (error) {
          finish(false);
          reject(error);
        }
      };
      worker.onerror = (event) => {
        if (measure && session === performanceCapture.recordingSession()) {
          performanceCapture.event('worker-error', { detail: { generation, message: event.message } });
        }
        finish(false);
        reject(new Error(`GPU geometry preparation failed: ${event.message}`));
      };
      worker.onmessageerror = () => {
        if (measure && session === performanceCapture.recordingSession()) {
          performanceCapture.event('worker-error', { detail: { generation, message: 'Unreadable worker message' } });
        }
        finish(false);
        reject(new Error('GPU geometry preparation returned an unreadable message.'));
      };
      try {
        const [padX, padY] = geometryPadding(type, options, width, height);
        worker.postMessage({ type, options, width, height, measure, gridDedup: gpuExperiments.gridDedup, includeScene, sceneOnly, padX, padY });
      } catch (error) {
        finish(false);
        reject(error);
      }
    });
  }

  private cancelGeometryWorkers(): void {
    this.geometryWorkers.forEach((cancel) => cancel());
  }

  async prepareCanvasScene(
    type: TilingType, options: RenderOptions, width: number, height: number,
  ): Promise<SceneGeometry[] | null> {
    const identity = JSON.stringify({ type, options, width, height });
    if (this.lastPenroseScene?.identity === identity) return this.lastPenroseScene.scene;
    const generation = ++this.preparationGeneration;
    this.cancelGeometryWorkers();
    const result = await this.prepareGeometryInWorker(type, options, width, height, generation, true, true);
    return generation === this.preparationGeneration ? result?.scene ?? null : null;
  }

  cancelPreparation(): void {
    this.preparationGeneration++;
    this.cancelGeometryWorkers();
  }

  geometryBuildTime(): number | null {
    return this.lastGeometryBuildMs;
  }

  releasePenroseScene(): void {
    this.lastPenroseScene = null;
    this.lastGeometryBuildMs = null;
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
    this.idleGeometryWorker?.terminate();
    this.idleGeometryWorker = null;
    this.lastPenroseScene = null;
    this.destroyGpu('unmount');
  }
}
