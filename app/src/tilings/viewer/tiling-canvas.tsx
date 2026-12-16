import { useEffect, useRef, useState, useCallback } from 'react';
import { useCanvas } from './use-canvas';
import { containsGeometryBounds, generateGeometryAsync, geometryFrameBounds, geometryVisibleBounds, SceneGeometry, withAdaptivePeriodicPadding } from '@/tilings/scene/visible-geometry';
import { panDeltaToScreen, renderRotation, rotatePoint } from '@/tilings/scene/view-transform';
import { TilingRenderer } from '@/tilings/draw/canvas/renderer';
import { Bounds } from '@/tilings/generate/polygon';
import { advanceAnimationPhases } from '@/tilings/scene/motion';
import { animationFrameInterval, CANVAS_FRAME_INTERVAL, displayRefreshInterval, gpuFrameInterval, nextAnimationFrameDeadline, nextRefreshAlignedDeadline } from '@/tilings/draw/frame-pacing';
import { AnimationPhases, TilingState } from '@/tilings/scene/state';
import { CanvasState } from '@/tilings/draw/canvas-state';
import { Button } from '@/ui/button';
import { ZoomIn, ZoomOut, Crosshair, Maximize, Minimize } from 'lucide-react';
import { InteractiveGpuRuntime, RendererSelection } from '@/tilings/draw/gpu/runtime';
import { performanceCapture } from '@/tilings/draw/performance-capture';
import { gpuExperiments } from '@/tilings/draw/gpu/experiments';
import { periodicShaderSupported } from '@/tilings/draw/gpu/periodic/wgsl';
import { createBuildIndicator } from './build-indicator';

const viewControlClassName = 'border-border bg-card/90 text-card-foreground shadow-sm backdrop-blur-sm hover:bg-card hover:text-primary';

export interface DisplayedPenroseFrame {
  frame: TilingState;
  scene: SceneGeometry[];
  width: number;
  height: number;
}

interface TilingCanvasProps {
  tilingState: TilingState;
  onStateChange: (updates: Partial<TilingState>) => void;
  onCanvasStateChange?: (canvasState: CanvasState) => void;
  onDisplayedPenroseFrame?: (frame: DisplayedPenroseFrame | null) => void;
  isFullscreen?: boolean;
  fullscreenError?: string | null;
  onToggleFullscreen?: () => void;
  fullscreenButtonRef?: React.RefObject<HTMLButtonElement>;
  playing: boolean;
  animationPhaseRef: React.MutableRefObject<AnimationPhases>;
  onAnimationPhase: (phases: AnimationPhases) => void;
  onAnimationError: (message: string) => void;
  rendererSelection: RendererSelection;
  showOverlayControls?: boolean;
  className?: string;
}

export function TilingCanvas({
  tilingState,
  onStateChange,
  onCanvasStateChange,
  onDisplayedPenroseFrame,
  isFullscreen = false,
  fullscreenError = null,
  onToggleFullscreen,
  fullscreenButtonRef,
  playing,
  animationPhaseRef,
  onAnimationPhase,
  onAnimationError,
  rendererSelection,
  showOverlayControls = true,
  className,
}: TilingCanvasProps) {
  const { canvasRef, containerRef, size } = useCanvas();
  const webgpuCanvasRef = useRef<HTMLCanvasElement>(null);
  const webglCanvasRef = useRef<HTMLCanvasElement>(null);
  const [canvasState, setCanvasState] = useState<CanvasState>({
    width: 0,
    height: 0,
    context: null,
    tileCount: 0,
    renderTime: 0,
    fps: 0, // Start with 0 FPS to show idle state
    renderer: 'canvas',
    rendererFallback: null,
    rendererDetail: null,
    tileCountAvailable: true,
  });
  const [isRenderingActive, setIsRenderingActive] = useState(false);
  const [compositeVisible, setCompositeVisible] = useState(false);
  const [penroseError, setPenroseError] = useState<string | null>(null);
  const [renderError, setRenderError] = useState<string | null>(null);
  const [penroseBuilding, setPenroseBuilding] = useState(false);
  const [showPenroseBuilding, setShowPenroseBuilding] = useState(false);
  const buildIndicatorRef = useRef<ReturnType<typeof createBuildIndicator> | null>(null);
  const [isPanning, setIsPanning] = useState(false);
  const [lastMousePos, setLastMousePos] = useState({ x: 0, y: 0 });
  const [lastTouchDistance, setLastTouchDistance] = useState<number | null>(null);
  const [fullscreenControlsVisible, setFullscreenControlsVisible] = useState(true);
  const fullscreenControlsRef = useRef<HTMLDivElement>(null);
  const fullscreenIdleTimerRef = useRef<NodeJS.Timeout>();
  const fullscreenControlsFocusedRef = useRef(false);
  const touchGestureRef = useRef<{ x: number; y: number; moved: boolean } | null>(null);
  const animationFrameRef = useRef<number>();
  const pendingRenderRef = useRef<boolean>(false);
  const renderTimeoutRef = useRef<NodeJS.Timeout>();
  const lastPanTime = useRef<number>(0);
  const lastRenderTime = useRef<number>(0);
  const frameInterval = 1000 / 60; // 60 FPS limit
  const lastTilingStateRef = useRef<string>('');
  const actualRenderCount = useRef<number>(0);
  const lastFPSUpdate = useRef<number>(performance.now());
  
  // Off-screen canvas for double buffering
  const offscreenCanvasRef = useRef<HTMLCanvasElement | null>(null);
  const lastPanState = useRef({ panX: 0, panY: 0, zoomLevel: 1 });
  const blitCount = useRef<number>(0);
  const isIdleTimeoutRef = useRef<NodeJS.Timeout>();
  const gpuRuntimeRef = useRef<InteractiveGpuRuntime | null>(null);
  const gpuWarmupFrameRef = useRef<number | null>(null);
  const gpuWarmupAfterPaintRef = useRef<number | null>(null);
  const mountedRef = useRef(true);
  const activeRendererRef = useRef<CanvasState['renderer']>('canvas');
  const compositeVisibleRef = useRef(false);
  const penroseRequestRef = useRef(0);
  const bufferRequestRef = useRef(0);
  const renderRequestRef = useRef(0);
  const penroseRunningRef = useRef(false);
  const penroseSceneRef = useRef<{ key: string; bounds: Bounds; scene: SceneGeometry[] } | null>(null);

  useEffect(() => {
    const indicator = createBuildIndicator(setShowPenroseBuilding);
    buildIndicatorRef.current = indicator;
    return () => {
      buildIndicatorRef.current = null;
      indicator.dispose();
    };
  }, []);

  useEffect(() => {
    const penrose = tilingState.currentTiling === 'penrose' && tilingState.patternParams.penroseType !== 'P1';
    buildIndicatorRef.current?.update(penrose && penroseBuilding, penrose && playing && !penroseError);
  }, [penroseBuilding, penroseError, playing, tilingState.currentTiling, tilingState.patternParams.penroseType]);

  const setActiveRenderer = (kind: CanvasState['renderer'], reason: string) => {
    const previous = activeRendererRef.current;
    activeRendererRef.current = kind;
    if (previous === kind || !performanceCapture.isRecording()) return;
    performanceCapture.event('renderer-change', {
      detail: { from: previous, to: kind, reason, fallback: gpuRuntimeRef.current?.fallbackReason() ?? null },
    });
  };
  if (!gpuRuntimeRef.current) gpuRuntimeRef.current = new InteractiveGpuRuntime(rendererSelection);

  useEffect(() => {
    if (gpuRuntimeRef.current?.setRendererSelection(rendererSelection)) {
      triggerRenderRef.current();
    }
  }, [rendererSelection]);

  const showFullscreenControls = useCallback(() => {
    if (!isFullscreen) return;
    if (fullscreenIdleTimerRef.current) clearTimeout(fullscreenIdleTimerRef.current);
    setFullscreenControlsVisible(true);
    fullscreenIdleTimerRef.current = setTimeout(() => {
      if (!fullscreenControlsFocusedRef.current && !fullscreenError) {
        setFullscreenControlsVisible(false);
      }
    }, 3000);
  }, [isFullscreen, fullscreenError]);

  useEffect(() => {
    if (fullscreenIdleTimerRef.current) clearTimeout(fullscreenIdleTimerRef.current);
    setFullscreenControlsVisible(true);
    if (!isFullscreen) return;
    canvasRef.current?.focus({ preventScroll: true });
    showFullscreenControls();
    return () => {
      if (fullscreenIdleTimerRef.current) clearTimeout(fullscreenIdleTimerRef.current);
    };
  }, [isFullscreen, showFullscreenControls, canvasRef]);

  useEffect(() => {
    if (isFullscreen && fullscreenError) {
      if (fullscreenIdleTimerRef.current) clearTimeout(fullscreenIdleTimerRef.current);
      setFullscreenControlsVisible(true);
    }
  }, [isFullscreen, fullscreenError]);

  // Initialize off-screen canvas for double buffering
  const BUFFER_PAD_RATIO = 0.75; // rendered margin on each side of the viewport
  const bufferPadRatio = tilingState.motion.rotate || tilingState.motion.colors !== 'off' ? 0 : BUFFER_PAD_RATIO;

  const initOffscreenCanvas = useCallback(() => {
    const canvas = canvasRef.current;
    if (!canvas) return null;
    
    if (!offscreenCanvasRef.current) {
      offscreenCanvasRef.current = document.createElement('canvas');
    }
    
    const offscreen = offscreenCanvasRef.current;
    // Offscreen canvas is larger than the viewport for pan range.
    offscreen.width = canvas.width + 2 * Math.ceil(size.width * bufferPadRatio * size.ratio);
    offscreen.height = canvas.height + 2 * Math.ceil(size.height * bufferPadRatio * size.ratio);
    const ctx = offscreen.getContext('2d');
    ctx?.setTransform(size.ratio, 0, 0, size.ratio, 0, 0);
    return ctx;
  }, [canvasRef, size, bufferPadRatio]);

  // Check if we need to re-render the offscreen buffer (non-pan changes)
  const needsBufferUpdate = useCallback(() => {
    const currentStateKey = [
      tilingState.currentTiling,
      tilingState.zoomLevel,
      tilingState.colorScheme,
      JSON.stringify(tilingState.customPalette),
      JSON.stringify(tilingState.motion),
      JSON.stringify(tilingState.renderStyle),
      tilingState.tileSize,
      tilingState.rotation,
      tilingState.rotationCenter,
      JSON.stringify(tilingState.patternParams),
    ].join('|');
    
    return currentStateKey !== lastTilingStateRef.current;
  }, [tilingState]);

  // Render tiles to off-screen buffer (expensive operation, only when needed)
  const renderToBuffer = useCallback(async (current: () => boolean = () => true): Promise<boolean> => {
    const request = ++bufferRequestRef.current;
    const offscreenCtx = initOffscreenCanvas();
    const canvas = canvasRef.current;
    if (!offscreenCtx || !offscreenCanvasRef.current || !canvas) return false;

    setIsRenderingActive(true);
    const startTime = performance.now();
    
    const offscreen = offscreenCanvasRef.current;
    const padX = (offscreen.width - canvas.width) / (2 * size.ratio);
    const padY = (offscreen.height - canvas.height) / (2 * size.ratio);
    const generated = await withAdaptivePeriodicPadding(
      tilingState.currentTiling, tilingState, padX, padY,
      (x, y) => generateGeometryAsync(tilingState.currentTiling, tilingState, size.width, size.height, x, y),
    );
    if (!mountedRef.current || request !== bufferRequestRef.current || !current()) return false;
    if (generated.padX !== padX || generated.padY !== padY) {
      offscreen.width = canvas.width + 2 * Math.floor(generated.padX * size.ratio);
      offscreen.height = canvas.height + 2 * Math.floor(generated.padY * size.ratio);
      offscreenCtx.setTransform(size.ratio, 0, 0, size.ratio, 0, 0);
    }
    const renderer = new TilingRenderer(offscreenCtx, size.width, size.height,
      (offscreen.width - canvas.width) / (2 * size.ratio),
      (offscreen.height - canvas.height) / (2 * size.ratio));
    const { tileCount, renderTime } = renderer.renderGeometry(generated.value, tilingState, startTime);
    lastTilingStateRef.current = [
      tilingState.currentTiling,
      tilingState.zoomLevel,
      tilingState.colorScheme,
      JSON.stringify(tilingState.customPalette),
      JSON.stringify(tilingState.motion),
      JSON.stringify(tilingState.renderStyle),
      tilingState.tileSize,
      tilingState.rotation,
      tilingState.rotationCenter,
      JSON.stringify(tilingState.patternParams),
    ].join('|');
    if (performanceCapture.isRecording()) {
      performanceCapture.event('canvas-buffer-render', {
        durationMs: renderTime, detail: { tiles: tileCount, includesGeometry: true },
      }, performance.timeOrigin + performance.now() - renderTime);
    }

    // Update canvas state with actual render count (only for expensive operations)
    const now = performance.now();
    actualRenderCount.current++;
    
    if (now - lastFPSUpdate.current >= 1000) {
      const fps = actualRenderCount.current; // This is actual expensive renders, not blits
      setCanvasState(prev => ({
        ...prev,
        tileCount,
        renderTime,
        width: canvasRef.current?.width || 0,
        height: canvasRef.current?.height || 0,
        context: canvasRef.current?.getContext('2d') || null,
        fps: fps
      }));
      actualRenderCount.current = 0;
      lastFPSUpdate.current = now;
    }
    
    // Store current pan state
    lastPanState.current = {
      panX: tilingState.panX,
      panY: tilingState.panY,
      zoomLevel: tilingState.zoomLevel
    };
    
    setIsRenderingActive(false);
    return true;
  }, [tilingState, canvasRef, initOffscreenCanvas, size]);

  // Fast blit from buffer to visible canvas (optimized for performance).
  // Converts the world-space pan delta to screen pixels (zoom + rotation).
  // Returns false when the pan has moved outside the buffered area.
  const blitToScreen = useCallback((): boolean => {
    const canvas = canvasRef.current;
    const ctx = canvas?.getContext('2d');
    const offscreen = offscreenCanvasRef.current;
    
    if (!ctx || !canvas || !offscreen || !offscreen.width || !offscreen.height) return true;

    // World pan delta since the buffer was rendered → screen pixels.
    const dwx = tilingState.panX - lastPanState.current.panX;
    const dwy = tilingState.panY - lastPanState.current.panY;
    const { x: dx, y: dy } = panDeltaToScreen({ x: dwx, y: dwy }, tilingState);
    
    const padX = (offscreen.width - canvas.width) / (2 * size.ratio);
    const padY = (offscreen.height - canvas.height) / (2 * size.ratio);
    const sourceX = padX - dx;
    const sourceY = padY - dy;

    // Pan exceeded the buffered area: caller must re-render the buffer.
    if (
      sourceX < 0 || sourceY < 0 ||
      sourceX > 2 * padX || sourceY > 2 * padY
    ) {
      return false;
    }
    
    ctx.setTransform(size.ratio, 0, 0, size.ratio, 0, 0);
    ctx.fillStyle = tilingState.renderStyle.groutColor;
    ctx.fillRect(0, 0, size.width, size.height);
    
    ctx.drawImage(
      offscreen,
      Math.round(sourceX * size.ratio), Math.round(sourceY * size.ratio), canvas.width, canvas.height,
      0, 0, size.width, size.height
    );
    
    blitCount.current++;
    return true;
  }, [tilingState, canvasRef, size]);

  // Set canvas to idle state after a delay
  const setIdleState = useCallback(() => {
    // Clear any existing timeout
    if (isIdleTimeoutRef.current) {
      clearTimeout(isIdleTimeoutRef.current);
    }
    
    // Set to idle after 500ms of no activity
    isIdleTimeoutRef.current = setTimeout(() => {
      setCanvasState(prev => ({ ...prev, fps: 0 }));
      setIsRenderingActive(false);
    }, 500);
  }, []);

  const renderPenroseFrame = useCallback(async (options: TilingState, request: number) => {
    const canvas = canvasRef.current;
    const runtime = gpuRuntimeRef.current;
    const webgpu = webgpuCanvasRef.current;
    const webgl2 = webglCanvasRef.current;
    if (!canvas || !runtime || !webgpu || !webgl2) throw new Error('The rendering canvas is unavailable.');
    const current = () => mountedRef.current && penroseRequestRef.current === request;
    const start = performance.now();
    const result = await runtime.render('penrose', options, size.width, size.height, size.ratio, { webgpu, webgl2 });
    if (!current() || result.stale) return false;
    let scene = result.scene;
    if (result.kind === 'canvas') {
      const pad = options.renderStyle.gridVisible ? options.renderStyle.gridWidth + 4 : 2;
      const needed = geometryFrameBounds(options, size.width, size.height, pad, pad);
      const key = JSON.stringify({
        tileSize: options.tileSize,
        patternParams: options.patternParams,
        groutWidth: options.renderStyle.groutWidth,
      });
      const cached = penroseSceneRef.current;
      if (cached?.key === key && containsGeometryBounds(cached.bounds, needed)) {
        scene = cached.scene;
      } else {
        scene = await runtime.prepareCanvasScene('penrose', options, size.width, size.height) ?? undefined;
        if (!current() || !scene) return false;
        penroseSceneRef.current = {
          key,
          bounds: geometryVisibleBounds('penrose', options, size.width, size.height, pad, pad),
          scene,
        };
      }
    }
    if (!scene) throw new Error('P2/P3 geometry is unavailable.');
    const buildTime = performance.now() - start;
    const stage = document.createElement('canvas');
    stage.width = canvas.width;
    stage.height = canvas.height;
    const context = stage.getContext('2d');
    if (!context) throw new Error('The staging canvas is unavailable.');
    if (result.pixels) {
      context.putImageData(new ImageData(result.pixels, stage.width, stage.height), 0, 0);
    }
    context.setTransform(size.ratio, 0, 0, size.ratio, 0, 0);
    const renderer = new TilingRenderer(context, size.width, size.height);
    const drawn = await renderer.renderGeometryAsync(scene, options, current, Boolean(result.pixels));
    if (!drawn || !current()) return false;
    const visible = canvas.getContext('2d');
    if (!visible) throw new Error('The display canvas is unavailable.');
    visible.setTransform(1, 0, 0, 1, 0, 0);
    visible.clearRect(0, 0, canvas.width, canvas.height);
    visible.drawImage(stage, 0, 0);
    onDisplayedPenroseFrame?.({ frame: options, scene, width: size.width, height: size.height });
    compositeVisibleRef.current = true;
    setCompositeVisible(true);
    setActiveRenderer(result.kind, 'penrose-composite');
    setCanvasState((prev) => ({
      ...prev,
      renderer: result.kind,
      rendererFallback: result.fallback,
      rendererDetail: result.rendererDetail,
      tileCount: scene.length,
      tileCountAvailable: true,
      renderTime: drawn.renderTime,
      fps: options.playing ? prev.fps : 0,
      buildTime,
      geometryBuildTime: runtime.geometryBuildTime() ?? undefined,
      frameTime: performance.now() - start,
      width: canvas.width,
      height: canvas.height,
    }));
    setPenroseError(null);
    return true;
  }, [canvasRef, size, onDisplayedPenroseFrame]);

  const clearPenroseFrame = useCallback(() => {
    if (!compositeVisibleRef.current) return;
    compositeVisibleRef.current = false;
    setCompositeVisible(false);
    penroseSceneRef.current = null;
    gpuRuntimeRef.current?.releasePenroseScene();
    onDisplayedPenroseFrame?.(null);
  }, [onDisplayedPenroseFrame]);

  // Main render function that decides whether to re-render buffer or just blit
  const renderTiling = useCallback(() => {
    if (!size.width || !size.height) return;
    const request = ++renderRequestRef.current;
    setRenderError(null);
    
    // Clear idle timeout since we're actively rendering
    if (isIdleTimeoutRef.current) {
      clearTimeout(isIdleTimeoutRef.current);
    }
    
    const render = async () => {
      try {
        const canvas = canvasRef.current;
        const runtime = gpuRuntimeRef.current;
        if (!canvas || !runtime) return;
        const directPeriodicStartup = gpuExperiments.periodicWgsl &&
          (rendererSelection === 'auto' || rendererSelection === 'webgpu') &&
          !!navigator.gpu && periodicShaderSupported(tilingState) &&
          tilingState.currentTiling !== 'penrose' && tilingState.currentTiling !== 'ammann-beenker';
        if (tilingState.currentTiling === 'penrose' && tilingState.patternParams.penroseType !== 'P1') {
          const request = ++penroseRequestRef.current;
          penroseRunningRef.current = true;
          setPenroseBuilding(true);
          try {
            await renderPenroseFrame(tilingState, request);
          } catch (error) {
            if (penroseRequestRef.current === request) {
              setPenroseError(error instanceof Error ? error.message : String(error));
            }
          } finally {
            if (penroseRequestRef.current === request) {
              penroseRunningRef.current = false;
              setPenroseBuilding(false);
            }
          }
          return;
        }
        penroseRequestRef.current++;
        if (penroseRunningRef.current) {
          penroseRunningRef.current = false;
          runtime.cancelPreparation();
          setPenroseBuilding(false);
        }
        setPenroseError(null);
        setCanvasState((prev) => prev.buildTime === undefined ? prev : {
          ...prev, buildTime: undefined, geometryBuildTime: undefined, frameTime: undefined,
        });
        if (
          runtime.canAttemptGpu() &&
          !runtime.isReady(tilingState.currentTiling, tilingState, size.width, size.height, size.ratio) &&
          !runtime.hasActiveGpu() &&
          !directPeriodicStartup
        ) {
          if ((!offscreenCanvasRef.current || needsBufferUpdate()) && !await renderToBuffer()) return;
          if (!blitToScreen()) {
            if (!await renderToBuffer()) return;
            blitToScreen();
          }
          clearPenroseFrame();
          setActiveRenderer('canvas', 'gpu-not-ready');
          setCanvasState((prev) => ({
            ...prev,
            renderer: 'canvas',
            rendererFallback: runtime.fallbackReason(),
            rendererDetail: null,
            width: canvas.width,
            height: canvas.height,
          }));
          if (gpuWarmupFrameRef.current === null) {
            gpuWarmupFrameRef.current = requestAnimationFrame(() => {
              gpuWarmupAfterPaintRef.current = requestAnimationFrame(() => {
                void runtime.warm(
                  tilingState.currentTiling,
                  tilingState,
                  size.width,
                  size.height,
                  size.ratio,
                  { webgpu: webgpuCanvasRef.current!, webgl2: webglCanvasRef.current! },
                ).then(() => {
                  gpuWarmupFrameRef.current = null;
                  gpuWarmupAfterPaintRef.current = null;
                  if (mountedRef.current) triggerRenderRef.current();
                }).catch((error) => {
                  gpuWarmupFrameRef.current = null;
                  gpuWarmupAfterPaintRef.current = null;
                  if (mountedRef.current) {
                    onAnimationError(error instanceof Error ? error.message : 'GPU preparation failed.');
                  }
                });
              });
            });
          }
          setIdleState();
          return;
        }
        let gpuSettled = false;
        const previewCurrent = () => mountedRef.current && renderRequestRef.current === request && !gpuSettled;
        const previewTimer = directPeriodicStartup && !runtime.hasActiveGpu()
          ? setTimeout(() => {
            void (async () => {
              if (!previewCurrent()) return;
              if ((!offscreenCanvasRef.current || needsBufferUpdate()) && !await renderToBuffer(previewCurrent)) return;
              if (!previewCurrent()) return;
              if (!blitToScreen()) {
                if (!await renderToBuffer(previewCurrent) || !previewCurrent()) return;
                blitToScreen();
              }
              clearPenroseFrame();
              setActiveRenderer('canvas', 'gpu-not-ready');
              setCanvasState((prev) => ({
                ...prev, renderer: 'canvas', rendererFallback: runtime.fallbackReason(),
                rendererDetail: null, width: canvas.width, height: canvas.height,
              }));
            })().catch((error: unknown) => {
              if (previewCurrent()) {
                setRenderError(`Unable to render startup preview: ${error instanceof Error ? error.message : String(error)}`);
              }
            });
          }, 300)
          : null;
        let gpuResult;
        try {
          gpuResult = await runtime.render(
            tilingState.currentTiling,
            tilingState,
            size.width,
            size.height,
            size.ratio,
            { webgpu: webgpuCanvasRef.current!, webgl2: webglCanvasRef.current! },
          );
        } finally {
          gpuSettled = true;
          if (previewTimer !== null) clearTimeout(previewTimer);
        }
        if (gpuResult.stale) return;
        setRenderError(null);
        if (gpuResult.submissionStart !== undefined && performanceCapture.isRecording()) {
          performanceCapture.event('static-draw-submission', {
            durationMs: gpuResult.renderTime, detail: { renderer: gpuResult.kind },
          }, performance.timeOrigin + gpuResult.submissionStart);
        }
        if (gpuResult.kind === 'canvas') {
          if ((!offscreenCanvasRef.current || needsBufferUpdate()) && !await renderToBuffer()) return;
          if (!blitToScreen()) {
            if (!await renderToBuffer()) return;
            blitToScreen();
          }
        }
        clearPenroseFrame();
        setActiveRenderer(gpuResult.kind, 'static-render');
        setCanvasState((prev) => ({
          ...prev,
          renderer: gpuResult.kind,
          rendererFallback: gpuResult.fallback,
          rendererDetail: gpuResult.rendererDetail,
          tileCount: gpuResult.kind === 'canvas' ? prev.tileCount : gpuResult.tileCount,
          tileCountAvailable: gpuResult.kind === 'canvas' ? prev.tileCountAvailable : gpuResult.tileCount >= 0,
          renderTime: gpuResult.renderTime,
          fps: gpuResult.kind === 'canvas' ? prev.fps : 60,
          width: canvas.width,
          height: canvas.height,
        }));
        setIdleState();
      } catch (error) {
        if (!mountedRef.current) return;
        setRenderError(error instanceof Error ? error.message : String(error));
        setIsRenderingActive(false);
        setPenroseBuilding(false);
      }
    };
    void render();
  }, [tilingState, rendererSelection, needsBufferUpdate, renderToBuffer, blitToScreen, setIdleState, size, canvasRef, renderPenroseFrame, clearPenroseFrame]);

  // Simple render call
  const triggerRender = useCallback(() => {
    renderTiling();
  }, [renderTiling]);
  const triggerRenderRef = useRef(triggerRender);
  triggerRenderRef.current = triggerRender;

  useEffect(() => {
    const runtime = gpuRuntimeRef.current;
    runtime?.setFailureHandler((message) => {
      if (!mountedRef.current) return;
      setActiveRenderer('canvas', 'gpu-failure');
      setCanvasState((prev) => ({
        ...prev,
        renderer: 'canvas',
        rendererFallback: message,
        rendererDetail: null,
      }));
      triggerRenderRef.current();
    });
    return () => runtime?.setFailureHandler(null);
  }, []);

  // Remove the separate animation loop since we're tracking FPS in renderTiling
  useEffect(() => {
    return () => {
      mountedRef.current = false;
      if (animationFrameRef.current) {
        cancelAnimationFrame(animationFrameRef.current);
      }
      if (gpuWarmupFrameRef.current !== null) cancelAnimationFrame(gpuWarmupFrameRef.current);
      if (gpuWarmupAfterPaintRef.current !== null) cancelAnimationFrame(gpuWarmupAfterPaintRef.current);
      gpuRuntimeRef.current?.destroy();
    };
  }, []);

  useEffect(() => {
    offscreenCanvasRef.current = null;
  }, [size, bufferPadRatio]);

  useEffect(() => {
    if (playing || !size.width || !size.height) return;
    const frame = requestAnimationFrame(() => {
      triggerRenderRef.current();
    });
    return () => cancelAnimationFrame(frame);
  }, [tilingState, size, bufferPadRatio, playing]);

  useEffect(() => {
    if (!playing || !size.width || !size.height) return;
    let frame = 0;
    let disposed = false;
    let previousTime: number | null = null;
    let nextDraw: number | null = null;
    let frameInterval = CANVAS_FRAME_INTERVAL;
    let minimumInterval = CANVAS_FRAME_INTERVAL;
    let lastCallback: number | null = null;
    const callbackGaps: number[] = [];
    let lastPhaseUpdate = 0;
    let lastStatsUpdate: number | null = null;
    let frameCount = 0;
    let renderer: TilingRenderer | undefined;
    let scene: SceneGeometry[] | undefined;
    let sceneBounds: Bounds | undefined;
    let warmupScheduled = false;
    let warmupPending = false;
    let holdStart: number | null = null;
    let gpuHandoff = false;
    let warmupFrame = 0;
    let warmupFrameAfterPaint = 0;

    const draw = async (time: number) => {
      if (disposed || document.hidden) return;
      performanceCapture.callback(time);
      if (lastCallback !== null) {
        callbackGaps.push(time - lastCallback);
        if (callbackGaps.length > 30) callbackGaps.shift();
      }
      lastCallback = time;
      const refresh = displayRefreshInterval(callbackGaps);
      if (previousTime === null) previousTime = time;
      const deadline = minimumInterval < CANVAS_FRAME_INTERVAL && refresh
        ? nextRefreshAlignedDeadline(time, nextDraw ?? time, frameInterval, refresh)
        : nextAnimationFrameDeadline(time, nextDraw ?? time, frameInterval);
      if (deadline === null) {
        frame = requestAnimationFrame(draw);
        return;
      }
      // While the GPU warms up, keep the first Canvas frame still instead of animating expensive Canvas frames.
      if (warmupPending && holdStart !== null) {
        previousTime = time;
        nextDraw = deadline;
        frame = requestAnimationFrame(draw);
        return;
      }
      if (holdStart !== null) {
        performanceCapture.event('startup-hold', { durationMs: performance.now() - holdStart });
        holdStart = null;
      }
      const elapsed = time - previousTime;
      previousTime = time;
      nextDraw = deadline;
      const phases = advanceAnimationPhases(animationPhaseRef.current, tilingState.motion, elapsed);
      const options = { ...tilingState, motion: { ...tilingState.motion, ...phases } };
      if (options.currentTiling === 'penrose' && options.patternParams.penroseType !== 'P1') {
        const request = ++penroseRequestRef.current;
        penroseRunningRef.current = true;
        setPenroseBuilding(true);
        try {
          const rendered = await renderPenroseFrame(options, request);
          if (disposed || !rendered) return;
          animationPhaseRef.current = phases;
          if (time - lastPhaseUpdate >= 250) {
            onAnimationPhase(phases);
            lastPhaseUpdate = time;
          }
          frameCount++;
          if (lastStatsUpdate === null) lastStatsUpdate = time;
          if (time - lastStatsUpdate >= 1000) {
            const fps = Math.round(frameCount * 1000 / (time - lastStatsUpdate));
            setCanvasState((prev) => ({ ...prev, fps }));
            frameCount = 0;
            lastStatsUpdate = time;
          }
        } catch (error) {
          if (!disposed) onAnimationError(error instanceof Error ? error.message : 'Animation rendering failed.');
          return;
        } finally {
          if (!disposed && penroseRequestRef.current === request) {
            penroseRunningRef.current = false;
            setPenroseBuilding(false);
          }
        }
        if (!disposed) frame = requestAnimationFrame(draw);
        return;
      }
      if (penroseRunningRef.current) {
        penroseRequestRef.current++;
        penroseRunningRef.current = false;
        gpuRuntimeRef.current?.cancelPreparation();
        setPenroseBuilding(false);
      }
      setPenroseError(null);
      setCanvasState((prev) => prev.buildTime === undefined ? prev : {
        ...prev, buildTime: undefined, geometryBuildTime: undefined, frameTime: undefined,
      });
      try {
        const frameStart = performance.now();
        const canvas = canvasRef.current;
        const runtime = gpuRuntimeRef.current;
        if (!canvas || !runtime) throw new Error('The animation canvas is unavailable.');
        const gpuReady = runtime.isReady(
          options.currentTiling, options, size.width, size.height, size.ratio,
        ) || runtime.hasActiveGpu();
        let gpuResult: Awaited<ReturnType<InteractiveGpuRuntime['render']>> | null = null;
        let preparedFrame = false;
        let result: { tileCount: number; renderTime: number };
        let submissionStart = 0;
        let rendererKind: CanvasState['renderer'] = 'canvas';
        let rendererFallback = runtime.fallbackReason();
        const renderCanvasFrame = async () => {
          if (activeRendererRef.current !== 'canvas') {
            setActiveRenderer('canvas', gpuResult ? 'gpu-returned-canvas' : 'gpu-not-ready');
            setCanvasState((prev) => ({
              ...prev,
              renderer: 'canvas',
              rendererFallback: runtime.fallbackReason(),
              rendererDetail: null,
            }));
          }
          if (!renderer) {
            const ctx = initOffscreenCanvas();
            const offscreen = offscreenCanvasRef.current;
            if (!ctx || !offscreen) throw new Error('The animation canvas is unavailable.');
            renderer = new TilingRenderer(ctx, size.width, size.height,
              (offscreen.width - canvas.width) / (2 * size.ratio),
              (offscreen.height - canvas.height) / (2 * size.ratio));
          }
          const movingView = options.rotationCenter === 'pattern' && options.motion.rotate;
          if (!scene || (movingView && sceneBounds && !containsGeometryBounds(
            sceneBounds, geometryVisibleBounds(options.currentTiling, options, size.width, size.height),
          ))) {
            sceneBounds = movingView
              ? geometryVisibleBounds(options.currentTiling, options, size.width, size.height, size.width * 0.75, size.height * 0.75)
              : undefined;
            scene = movingView
              ? await generateGeometryAsync(
                options.currentTiling, options, size.width, size.height,
                size.width * 0.75, size.height * 0.75,
              )
              : await renderer.prepareGeometryAsync(options.currentTiling, options);
            preparedFrame = true;
          }
          if (!scene) throw new Error('The animation geometry is unavailable.');
          submissionStart = performance.now();
          const canvasResult = renderer.renderGeometry(scene, options, submissionStart);
          lastPanState.current = { panX: options.panX, panY: options.panY, zoomLevel: options.zoomLevel };
          if (!blitToScreen()) throw new Error('The animation frame could not be displayed.');
          return canvasResult;
        };

        if (gpuReady) {
          gpuResult = await runtime.render(
            options.currentTiling,
            options,
            size.width,
            size.height,
            size.ratio,
            { webgpu: webgpuCanvasRef.current!, webgl2: webglCanvasRef.current! },
          );
          if (gpuResult.stale) {
            frame = requestAnimationFrame(draw);
            return;
          }
          result = gpuResult;
          submissionStart = gpuResult.submissionStart ?? 0;
          rendererKind = gpuResult.kind;
          rendererFallback = gpuResult.fallback;
          preparedFrame = gpuHandoff || gpuResult.prepared;
          gpuHandoff = false;
          if (gpuResult.kind === 'canvas') {
            result = await renderCanvasFrame();
          }
        } else {
          result = await renderCanvasFrame();
          if (runtime.canAttemptGpu() && !warmupScheduled) {
            warmupScheduled = true;
            warmupPending = true;
            holdStart = performance.now();
            warmupFrame = requestAnimationFrame(() => {
              warmupFrameAfterPaint = requestAnimationFrame(() => {
                void runtime.warm(
                  options.currentTiling,
                  options,
                  size.width,
                  size.height,
                  size.ratio,
                  { webgpu: webgpuCanvasRef.current!, webgl2: webglCanvasRef.current! },
                ).then(() => {
                  if (!disposed && runtime.isReady(
                    options.currentTiling, options, size.width, size.height, size.ratio,
                  )) gpuHandoff = true;
                }).catch((error) => {
                  if (!disposed) onAnimationError(
                    error instanceof Error ? error.message : 'GPU preparation failed.',
                  );
                }).finally(() => {
                  warmupPending = false;
                });
              });
            });
          }
        }
        clearPenroseFrame();
        // ?uncapped=1 draws GPU frames on every display refresh so the GPU stays busy at full clock.
        const minimum = rendererKind === 'canvas'
          ? CANVAS_FRAME_INTERVAL
          : gpuExperiments.uncapped ? 1 : gpuFrameInterval(refresh);
        if (Math.abs(minimum - minimumInterval) > 0.5 && performanceCapture.isRecording()) {
          performanceCapture.event('frame-pacing', {
            detail: { renderer: rendererKind, targetMs: minimum, refreshMs: refresh, uncapped: gpuExperiments.uncapped ? 1 : 0 },
          });
        }
        minimumInterval = minimum;
        const interval = animationFrameInterval(
          frameInterval, performance.now() - frameStart, preparedFrame, minimum,
        );
        if (!disposed && !document.hidden && performanceCapture.isRecording()) {
          performanceCapture.submission(submissionStart);
          performanceCapture.draw(result.renderTime, rendererKind, preparedFrame, submissionStart);
        }
        if (gpuResult && preparedFrame) {
          setActiveRenderer(gpuResult.kind, 'gpu-prepared');
          setCanvasState((prev) => ({
            ...prev,
            renderer: gpuResult!.kind,
            rendererFallback: gpuResult!.fallback,
            rendererDetail: gpuResult!.rendererDetail,
            tileCount: result.tileCount,
            tileCountAvailable: result.tileCount >= 0,
            renderTime: result.renderTime,
            width: canvas.width,
            height: canvas.height,
          }));
          frameCount = 0;
          lastStatsUpdate = time;
        }
        if (interval > frameInterval) nextDraw = Math.max(nextDraw, time + interval);
        frameInterval = interval;
        animationPhaseRef.current = phases;
        if (time - lastPhaseUpdate >= 250) {
          onAnimationPhase(phases);
          lastPhaseUpdate = time;
        }
        frameCount++;
        if (isIdleTimeoutRef.current) clearTimeout(isIdleTimeoutRef.current);
        if (lastStatsUpdate === null) lastStatsUpdate = time;
        if (time - lastStatsUpdate >= 1000) {
          const fps = Math.round(frameCount * 1000 / (time - lastStatsUpdate));
          setActiveRenderer(rendererKind, 'frame-stats');
          setCanvasState((prev) => ({
            ...prev, tileCount: result.tileCount, tileCountAvailable: result.tileCount >= 0, renderTime: result.renderTime,
            fps, width: canvasRef.current?.width || 0, height: canvasRef.current?.height || 0,
            renderer: rendererKind, rendererFallback, rendererDetail: gpuResult?.rendererDetail ?? null,
          }));
          frameCount = 0;
          lastStatsUpdate = time;
        }
      } catch (error) {
        onAnimationError(error instanceof Error ? error.message : 'Animation rendering failed.');
        return;
      }
      frame = requestAnimationFrame(draw);
    };

    const onVisibilityChange = () => {
      performanceCapture.event('visibility', { detail: { visible: !document.hidden } });
      performanceCapture.resetFrameIntervals();
      previousTime = null;
      nextDraw = null;
      lastStatsUpdate = null;
      frameCount = 0;
      if (document.hidden) cancelAnimationFrame(frame);
      else if (!disposed) frame = requestAnimationFrame(draw);
    };
    document.addEventListener('visibilitychange', onVisibilityChange);
    if (!document.hidden) frame = requestAnimationFrame(draw);
    return () => {
      performanceCapture.resetFrameIntervals();
      disposed = true;
      if (tilingState.currentTiling === 'penrose' && tilingState.patternParams.penroseType !== 'P1') {
        penroseRequestRef.current++;
        gpuRuntimeRef.current?.cancelPreparation();
        penroseRunningRef.current = false;
        setPenroseBuilding(false);
      }
      cancelAnimationFrame(frame);
      cancelAnimationFrame(warmupFrame);
      cancelAnimationFrame(warmupFrameAfterPaint);
      document.removeEventListener('visibilitychange', onVisibilityChange);
    };
  }, [playing, tilingState, size, bufferPadRatio, initOffscreenCanvas, blitToScreen, canvasRef, animationPhaseRef, onAnimationPhase, onAnimationError, renderPenroseFrame, clearPenroseFrame]);

  // Notify parent of canvas state changes
  useEffect(() => {
    if (onCanvasStateChange) {
      onCanvasStateChange(canvasState);
    }
  }, [canvasState, onCanvasStateChange]);

  // Convert a screen-pixel drag delta to a world-space pan delta
  // (inverse of the renderer's rotate+zoom transform).
  const screenDeltaToWorld = useCallback(
    (dx: number, dy: number) => {
      const theta = tilingState.rotationCenter === 'view'
        ? (-renderRotation({ ...tilingState, motion: { ...tilingState.motion, ...animationPhaseRef.current } }) * Math.PI) / 180
        : 0;
      const z = tilingState.zoomLevel;
      return rotatePoint({ x: dx / z, y: dy / z }, theta);
    },
    [tilingState, animationPhaseRef]
  );

  const handleMouseDown = (e: React.MouseEvent) => {
    setIsPanning(true);
    setLastMousePos({ x: e.clientX, y: e.clientY });
  };

  const handleMouseMove = (e: React.MouseEvent) => {
    if (isPanning) {
      const deltaX = e.clientX - lastMousePos.x;
      const deltaY = e.clientY - lastMousePos.y;
      const world = screenDeltaToWorld(deltaX, deltaY);
      
      onStateChange({
        panX: tilingState.panX + world.x,
        panY: tilingState.panY + world.y
      });
      
      setLastMousePos({ x: e.clientX, y: e.clientY });
    }
  };

  const handleMouseUp = () => {
    setIsPanning(false);
  };

  useEffect(() => {
    const canvas = canvasRef.current;
    if (!canvas) return;
    const handleWheel = (event: WheelEvent) => {
      if (event.deltaY === 0) return;
      event.preventDefault();
      const delta = event.deltaY > 0 ? 0.9 : 1.1;
      onStateChange({
        zoomLevel: Math.max(0.1, Math.min(5, tilingState.zoomLevel * delta)),
      });
    };
    canvas.addEventListener('wheel', handleWheel, { passive: false });
    return () => canvas.removeEventListener('wheel', handleWheel);
  }, [canvasRef, onStateChange, tilingState.zoomLevel]);

  useEffect(() => {
    const canvas = canvasRef.current;
    if (!canvas) return;
    const preventTouchScroll = (event: TouchEvent) => event.preventDefault();
    canvas.addEventListener('touchmove', preventTouchScroll, { passive: false });
    return () => canvas.removeEventListener('touchmove', preventTouchScroll);
  }, [canvasRef]);

  const handleTouchStart = (e: React.TouchEvent) => {
    canvasRef.current?.focus({ preventScroll: true });
    if (e.touches.length === 2) {
      touchGestureRef.current = { x: 0, y: 0, moved: true };
      showFullscreenControls();
      // Two finger touch - prepare for pinch zoom
      const touch1 = e.touches[0];
      const touch2 = e.touches[1];
      const distance = Math.sqrt(
        Math.pow(touch2.clientX - touch1.clientX, 2) + 
        Math.pow(touch2.clientY - touch1.clientY, 2)
      );
      setLastTouchDistance(distance);
    } else if (e.touches.length === 1) {
      const touch = e.touches[0];
      touchGestureRef.current = { x: touch.clientX, y: touch.clientY, moved: false };
      // Single finger touch - prepare for panning
      setIsPanning(true);
      setLastMousePos({ x: touch.clientX, y: touch.clientY });
    }
  };

  const handleTouchMove = (e: React.TouchEvent) => {
    if (e.touches.length && touchGestureRef.current) {
      const touch = e.touches[0];
      const distance = Math.hypot(
        touch.clientX - touchGestureRef.current.x,
        touch.clientY - touchGestureRef.current.y,
      );
      if (distance > 8) {
        touchGestureRef.current.moved = true;
        showFullscreenControls();
      }
    }
    if (e.touches.length === 2 && lastTouchDistance !== null) {
      // Two finger move - pinch zoom
      const touch1 = e.touches[0];
      const touch2 = e.touches[1];
      const currentDistance = Math.sqrt(
        Math.pow(touch2.clientX - touch1.clientX, 2) + 
        Math.pow(touch2.clientY - touch1.clientY, 2)
      );
      const scale = currentDistance / lastTouchDistance;
      const newZoom = Math.max(0.1, Math.min(5, tilingState.zoomLevel * scale));
      onStateChange({ zoomLevel: newZoom });
      setLastTouchDistance(currentDistance);
    } else if (e.touches.length === 1 && isPanning) {
      // Single finger move - panning
      const touch = e.touches[0];
      const deltaX = touch.clientX - lastMousePos.x;
      const deltaY = touch.clientY - lastMousePos.y;
      const world = screenDeltaToWorld(deltaX, deltaY);
      
      onStateChange({
        panX: tilingState.panX + world.x,
        panY: tilingState.panY + world.y
      });
      
      setLastMousePos({ x: touch.clientX, y: touch.clientY });
    }
  };

  const handleTouchEnd = (e: React.TouchEvent) => {
    const gesture = touchGestureRef.current;
    if (e.touches.length < 2) {
      setLastTouchDistance(null);
    }
    if (e.touches.length === 0) {
      setIsPanning(false);
      if (isFullscreen && gesture && !gesture.moved) {
        if (fullscreenControlsVisible) {
          if (fullscreenIdleTimerRef.current) clearTimeout(fullscreenIdleTimerRef.current);
          setFullscreenControlsVisible(false);
        } else {
          showFullscreenControls();
        }
      }
      touchGestureRef.current = null;
    }
  };

  const handleControlFocus = () => {
    fullscreenControlsFocusedRef.current = true;
    showFullscreenControls();
  };

  const handleControlBlur = () => {
    const controls = fullscreenControlsRef.current;
    requestAnimationFrame(() => {
      const focused = Boolean(controls?.contains(document.activeElement));
      fullscreenControlsFocusedRef.current = focused;
      if (!focused) showFullscreenControls();
    });
  };

  const handleZoomIn = () => {
    const newZoom = Math.min(5, tilingState.zoomLevel * 1.2);
    onStateChange({ zoomLevel: newZoom });
  };

  const handleZoomOut = () => {
    const newZoom = Math.max(0.1, tilingState.zoomLevel * 0.8);
    onStateChange({ zoomLevel: newZoom });
  };

  const handleFitToScreen = () => {
    onStateChange({
      zoomLevel: 1,
      panX: 0,
      panY: 0
    });
  };

  return (
    <div
      ref={containerRef}
      className={`tiling-canvas-component flex-1 relative bg-white min-w-0 min-h-0 ${className ?? ''} ${
        isFullscreen && !fullscreenControlsVisible && !fullscreenError
          ? 'fullscreen-controls-hidden'
          : ''
      }`}
      onPointerMove={(event) => {
        if (event.pointerType === 'mouse') showFullscreenControls();
      }}
      onKeyDown={showFullscreenControls}
      data-fullscreen-controls={isFullscreen
        ? fullscreenControlsVisible || Boolean(fullscreenError) ? 'visible' : 'hidden'
        : undefined}
    >
      <canvas
        ref={canvasRef}
        className={`tiling-canvas absolute inset-0 w-full h-full outline-none ${
          isPanning ? 'cursor-grabbing' : 'cursor-move'
        }`}
        tabIndex={-1}
        onPointerDown={() => canvasRef.current?.focus({ preventScroll: true })}
        onMouseDown={handleMouseDown}
        onMouseMove={handleMouseMove}
        onMouseUp={handleMouseUp}
        onMouseLeave={handleMouseUp}
        onTouchStart={handleTouchStart}
        onTouchMove={handleTouchMove}
        onTouchEnd={handleTouchEnd}
        data-active-renderer={compositeVisible || canvasState.renderer === 'canvas' ? 'true' : undefined}
        data-composite-renderer={compositeVisible ? canvasState.renderer : undefined}
      />
      <canvas
        ref={webgpuCanvasRef}
        className={`tiling-canvas absolute inset-0 w-full h-full pointer-events-none ${
          canvasState.renderer === 'webgpu' && !compositeVisible ? 'block' : 'hidden'
        }`}
        data-active-renderer={canvasState.renderer === 'webgpu' && !compositeVisible ? 'true' : undefined}
        aria-hidden="true"
        width={Math.round(size.width * size.ratio)}
        height={Math.round(size.height * size.ratio)}
      />
      <canvas
        ref={webglCanvasRef}
        className={`tiling-canvas absolute inset-0 w-full h-full pointer-events-none ${
          canvasState.renderer === 'webgl2' && !compositeVisible ? 'block' : 'hidden'
        }`}
        data-active-renderer={canvasState.renderer === 'webgl2' && !compositeVisible ? 'true' : undefined}
        aria-hidden="true"
        width={Math.round(size.width * size.ratio)}
        height={Math.round(size.height * size.ratio)}
      />

      {(showPenroseBuilding || penroseError || renderError) && (
        <div
          role={penroseError || renderError ? 'alert' : 'status'}
          className="absolute bottom-4 left-4 rounded bg-card/90 p-2 text-sm text-card-foreground shadow"
        >
          {renderError || penroseError
            ? `Rendering failed: ${renderError ?? penroseError}. The previous frame is retained when available.`
            : 'Building P2/P3 frame…'}
          {showPenroseBuilding && (
            <Button variant="outline" size="sm" disabled={!penroseBuilding} onClick={() => {
              penroseRequestRef.current++;
              gpuRuntimeRef.current?.cancelPreparation();
              penroseRunningRef.current = false;
              setPenroseBuilding(false);
              setPenroseError('Rendering cancelled');
              if (playing) onAnimationError('Rendering cancelled.');
            }}>Cancel</Button>
          )}
        </div>
      )}
      
      {showOverlayControls && (
        <div
          ref={fullscreenControlsRef}
          className={`absolute top-4 right-4 space-y-2 transition-opacity duration-200 motion-reduce:transition-none ${
            isFullscreen && !fullscreenControlsVisible && !fullscreenError
              ? 'opacity-0 pointer-events-none'
              : 'opacity-100'
          }`}
          onFocusCapture={handleControlFocus}
          onBlurCapture={handleControlBlur}
          data-fullscreen-overlay="true"
        >
          <div role="group" aria-label="View controls" className="flex items-center gap-1.5">
            <Button
              variant="outline"
              size="icon"
              className={viewControlClassName}
              onClick={handleZoomOut}
              title="Zoom Out"
              aria-label="Zoom Out"
            >
              <ZoomOut className="h-4 w-4" />
            </Button>
            <span
              aria-label={`Zoom level ${Math.round(tilingState.zoomLevel * 100)}%`}
              className="flex h-10 w-14 items-center justify-center rounded-md border border-border bg-card/90 font-mono text-xs text-card-foreground shadow-sm backdrop-blur-sm"
            >
              {Math.round(tilingState.zoomLevel * 100)}%
            </span>
            <Button
              variant="outline"
              size="icon"
              className={viewControlClassName}
              onClick={handleZoomIn}
              title="Zoom In"
              aria-label="Zoom In"
            >
              <ZoomIn className="h-4 w-4" />
            </Button>
            <Button
              variant="outline"
              size="icon"
              className={viewControlClassName}
              onClick={handleFitToScreen}
              title="Fit to Screen"
              aria-label="Fit to Screen"
            >
              <Crosshair className="h-4 w-4" />
            </Button>
            {onToggleFullscreen && (
              <Button
                ref={fullscreenButtonRef}
                variant="outline"
                size="icon"
                className={viewControlClassName}
                onClick={onToggleFullscreen}
                title={isFullscreen ? 'Exit Fullscreen' : 'Toggle Fullscreen'}
                aria-label={isFullscreen ? 'Exit Fullscreen' : 'Toggle Fullscreen'}
              >
                {isFullscreen ? <Minimize className="h-4 w-4" /> : <Maximize className="h-4 w-4" />}
              </Button>
            )}
          </div>
          {isFullscreen && fullscreenError && (
            <div role="alert" className="bg-card text-destructive shadow-md rounded-md p-2 text-sm">
              Unable to change fullscreen: {fullscreenError}
            </div>
          )}
        </div>
      )}
    </div>
  );
}
