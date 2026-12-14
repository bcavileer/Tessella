import { useCallback, useEffect, useRef, useState, useSyncExternalStore } from 'react';
import { DisplayedPenroseFrame, TilingCanvas } from '@/components/tiling-canvas';
import { TilingSidebar } from '@/components/tiling-sidebar';
import { TilingControls } from '@/components/tiling-controls';
import { PatternControls } from '@/components/pattern-controls';
import { TilingAbout } from '@/components/tiling-about';
import { LearningGuide } from '@/components/learning-guide';
import { TilingInspector } from '@/components/tiling-inspector';
import { PWAInstallPrompt } from '@/components/pwa-install-prompt';
import { TilingState, TilingType, CanvasState, MotionSettings, AnimationPhases, RotationCenter } from '@/types/tiling';
import { Button } from '@/components/ui/button';
import * as Dialog from '@radix-ui/react-dialog';
import { Menu, MoreHorizontal, X } from 'lucide-react';
import { Link } from 'wouter';
import { useTheme } from '@/hooks/use-theme';
import {
  Dialog as DiagnosticsDialog,
  DialogContent,
  DialogDescription,
  DialogHeader,
  DialogTitle,
  DialogTrigger,
} from '@/components/ui/dialog';
import { getTiling } from '@/lib/tilings';
import { readPermalink, writePermalink } from '@/lib/permalink';
import { toast } from '@/hooks/use-toast';
import { randomizeTiling } from '@/lib/randomize';
import { renderPenroseSvg, renderTilingSvg } from '@/lib/tilings/tiling-svg';
import { panForRotationCenter, TilingRenderer } from '@/lib/tilings/tiling-algorithms';
import { GpuBenchmark } from '@/components/gpu-benchmark';
import { GpuParity } from '@/components/gpu-parity';
import { performanceCapture } from '@/lib/performance-capture';
import {
  readRendererSelection,
  rememberRendererSelection,
  InteractiveGpuRuntime,
  RendererSelection,
} from '@/lib/gpu/gpu-runtime';

function warnInvalidLink(invalid: string[]) {
  if (invalid.length) {
    toast({
      variant: 'destructive',
      title: 'Some link settings were invalid',
      description: `Defaults were used for: ${invalid.join(', ')}.`,
    });
  }
}

export default function Home() {
  const { preference, changePreference } = useTheme();
  const benchmarkMode = new URLSearchParams(window.location.search).has('bench');
  const parityMode = new URLSearchParams(window.location.search).has('parity');
  const [initialLink] = useState(() => readPermalink(window.location.search));
  const [tilingState, setTilingState] = useState<TilingState>(() => ({
    ...initialLink.state,
    playing: initialLink.state.playing &&
      (initialLink.state.motion.rotate || initialLink.state.motion.colors !== 'off'),
  }));
  const playing = tilingState.playing;
  const animationPhaseRef = useRef<AnimationPhases>({
    rotationPhase: initialLink.state.motion.rotationPhase,
    colorPhase: initialLink.state.motion.colorPhase,
  });
  const [displayedPhase, setDisplayedPhase] = useState<AnimationPhases>(animationPhaseRef.current);
  const [canvasState, setCanvasState] = useState<CanvasState>({
    width: 0,
    height: 0,
    context: null,
    tileCount: 0,
    renderTime: 0,
    fps: 60,
    renderer: 'canvas',
    rendererFallback: null,
    rendererDetail: null,
    tileCountAvailable: true,
  });
  const [sidebarCollapsed, setSidebarCollapsed] = useState(false);
  const [isMobile, setIsMobile] = useState(() => window.matchMedia('(max-width: 639px)').matches);
  const [mobileControlsOpen, setMobileControlsOpen] = useState(false);
  const [headerActionsOpen, setHeaderActionsOpen] = useState(false);
  const [isFullscreen, setIsFullscreen] = useState(false);
  const [fullscreenError, setFullscreenError] = useState<string | null>(null);
  const [rendererSelection, setRendererSelection] = useState<RendererSelection>(
    () => readRendererSelection(),
  );
  const capture = useSyncExternalStore(performanceCapture.subscribe, performanceCapture.getState);
  const canvasWrapperRef = useRef<HTMLDivElement>(null);
  const sidebarRef = useRef<HTMLElement>(null);
  const mobileControlsButtonRef = useRef<HTMLButtonElement>(null);
  const desktopSidebarButtonRef = useRef<HTMLButtonElement>(null);
  const headerActionsRef = useRef<HTMLDivElement>(null);
  const headerActionsButtonRef = useRef<HTMLButtonElement>(null);
  const fullscreenButtonRef = useRef<HTMLButtonElement>(null);
  const wasFullscreenRef = useRef(false);
  const displayedPenroseFrame = useRef<DisplayedPenroseFrame | null>(null);
  const exportRuntime = useRef<InteractiveGpuRuntime | null>(null);
  const exportRequest = useRef(0);
  const [exporting, setExporting] = useState(false);

  const rememberPenroseFrame = useCallback((frame: DisplayedPenroseFrame | null) => {
    displayedPenroseFrame.current = frame;
  }, []);

  useEffect(() => () => {
    exportRequest.current++;
    exportRuntime.current?.destroy();
  }, []);

  useEffect(() => {
    performanceCapture.context(tilingState, rendererSelection, canvasState);
  }, [tilingState, rendererSelection, canvasState, capture.status]);

  const startCapture = () => {
    performanceCapture.start();
    performanceCapture.context(tilingState, rendererSelection, canvasState);
  };

  const downloadCapture = () => {
    if (!capture.report) return;
    const url = URL.createObjectURL(new Blob([JSON.stringify(capture.report, null, 2)], { type: 'application/json' }));
    const link = document.createElement('a');
    link.href = url;
    link.download = 'tessella-performance.json';
    link.click();
    URL.revokeObjectURL(url);
  };

  const captureStartup = () => {
    const url = new URL(window.location.href);
    url.searchParams.set('perfCapture', 'startup');
    window.location.assign(url);
  };

  useEffect(() => {
    if (sidebarRef.current) sidebarRef.current.inert = sidebarCollapsed;
  }, [sidebarCollapsed, isMobile]);

  useEffect(() => {
    const query = window.matchMedia('(max-width: 639px)');
    const onChange = (event: MediaQueryListEvent) => {
      setMobileControlsOpen(false);
      setIsMobile(event.matches);
    };
    query.addEventListener('change', onChange);
    return () => query.removeEventListener('change', onChange);
  }, []);

  useEffect(() => {
    const closeActionsOnOutsidePointer = (event: PointerEvent) => {
      const actions = headerActionsRef.current;
      if (!headerActionsOpen || actions?.contains(event.target as Node)) return;
      if (document.querySelector('[role="dialog"][data-state="open"]')) return;
      setHeaderActionsOpen(false);
    };
    const closeActionsOnEscape = (event: KeyboardEvent) => {
      if (event.key !== 'Escape' || !headerActionsOpen ||
        document.querySelector('[role="dialog"][data-state="open"]')) return;
      setHeaderActionsOpen(false);
      headerActionsButtonRef.current?.focus();
    };
    document.addEventListener('pointerdown', closeActionsOnOutsidePointer);
    document.addEventListener('keydown', closeActionsOnEscape);
    return () => {
      document.removeEventListener('pointerdown', closeActionsOnOutsidePointer);
      document.removeEventListener('keydown', closeActionsOnEscape);
    };
  }, [headerActionsOpen]);

  useEffect(() => {
    warnInvalidLink(initialLink.invalid);
    const handlePopState = () => {
      const link = readPermalink(window.location.search);
      warnInvalidLink(link.invalid);
      const canPlay = link.state.motion.rotate || link.state.motion.colors !== 'off';
      animationPhaseRef.current = {
        rotationPhase: link.state.motion.rotationPhase,
        colorPhase: link.state.motion.colorPhase,
      };
      setDisplayedPhase(animationPhaseRef.current);
      setTilingState({ ...link.state, playing: canPlay ? link.state.playing : false });
    };
    window.addEventListener('popstate', handlePopState);
    return () => window.removeEventListener('popstate', handlePopState);
  }, [initialLink]);

  useEffect(() => {
    const timeout = window.setTimeout(() => {
      const url = writePermalink(new URL(window.location.href), tilingState);
      window.history.replaceState(window.history.state, '', url);
    }, 250);
    return () => window.clearTimeout(timeout);
  }, [tilingState]);

  const handleCopyLink = async () => {
    const url = writePermalink(new URL(window.location.href), tilingState);
    window.history.replaceState(window.history.state, '', url);
    try {
      await navigator.clipboard.writeText(url.href);
      toast({ title: 'Link copied', description: 'Share it to restore these settings.' });
    } catch {
      toast({ variant: 'destructive', title: 'Could not copy link', description: 'Copy the address from your browser instead.' });
    }
  };

  const updateTilingState = (updates: Partial<TilingState>) => {
    setTilingState(prev => ({ ...prev, ...updates }));
  };

  const changeRenderer = (selection: RendererSelection) => {
    rememberRendererSelection(selection);
    setRendererSelection(selection);
  };

  const currentFrame = (): TilingState => ({
    ...tilingState,
    motion: { ...tilingState.motion, ...animationPhaseRef.current },
  });

  const updateMotion = (changes: Partial<MotionSettings>) => {
    const motion = { ...tilingState.motion, ...animationPhaseRef.current, ...changes };
    if (motion.linked) {
      motion.colorSpeed = motion.rotationSpeed;
      motion.colorPhase = motion.rotationPhase;
    }
    animationPhaseRef.current = { rotationPhase: motion.rotationPhase, colorPhase: motion.colorPhase };
    setDisplayedPhase(animationPhaseRef.current);
    setTilingState((prev) => ({ ...prev, motion }));
    if ((changes.rotate === false && tilingState.motion.colors === 'off') ||
        (changes.colors === 'off' && !tilingState.motion.rotate)) {
      setTilingState((prev) => ({ ...prev, playing: false }));
    }
  };

  const changePlaying = (next: boolean) => {
    if (!next) updateMotion({});
    setTilingState((prev) => ({ ...prev, playing: next }));
  };

  const changeRotationCenter = (center: RotationCenter) => {
    setTilingState((previous) => {
      if (previous.rotationCenter === center) return previous;
      const current = { ...previous, motion: { ...previous.motion, ...animationPhaseRef.current } };
      const pan = panForRotationCenter(current, center);
      return { ...previous, rotationCenter: center, panX: pan.x, panY: pan.y };
    });
  };

  const handleAnimationError = useCallback((message: string) => {
    setDisplayedPhase(animationPhaseRef.current);
    setTilingState((prev) => ({
      ...prev,
      playing: false,
      motion: { ...prev.motion, ...animationPhaseRef.current },
    }));
    toast({ variant: 'destructive', title: 'Animation paused', description: message });
  }, []);

  const handleTilingSelect = (tiling: TilingType) => {
    updateTilingState({ currentTiling: tiling });
  };

  const handleCanvasStateChange = useCallback((
    newCanvasState: CanvasState,
  ) => {
    setCanvasState((previous) =>
      JSON.stringify(previous) === JSON.stringify(newCanvasState)
        ? previous
        : newCanvasState
    );
  }, []);

  const handleFullscreen = useCallback(async () => {
    setFullscreenError(null);
    try {
      const wrapper = canvasWrapperRef.current;
      if (!wrapper || !wrapper.requestFullscreen || !document.exitFullscreen) {
        throw new Error('Fullscreen is unavailable in this browser.');
      }
      if (document.fullscreenElement === wrapper) {
        await document.exitFullscreen();
      } else if (document.fullscreenElement) {
        throw new Error('Another element is already fullscreen.');
      } else {
        await wrapper.requestFullscreen();
      }
    } catch (error) {
      const message = error instanceof Error ? error.message : 'Fullscreen request failed.';
      if (document.fullscreenElement === canvasWrapperRef.current) {
        setFullscreenError(message);
      } else {
        toast({ variant: 'destructive', title: 'Unable to change fullscreen', description: message });
      }
    }
  }, []);

  useEffect(() => {
    const handleChange = () => {
      const active = document.fullscreenElement === canvasWrapperRef.current;
      if (wasFullscreenRef.current && !active) fullscreenButtonRef.current?.focus();
      wasFullscreenRef.current = active;
      setIsFullscreen(active);
    };
    const handleEscape = (event: KeyboardEvent) => {
      if (event.key === 'Escape' && document.fullscreenElement === canvasWrapperRef.current) {
        void handleFullscreen();
      }
    };
    document.addEventListener('fullscreenchange', handleChange);
    document.addEventListener('keydown', handleEscape);
    return () => {
      document.removeEventListener('fullscreenchange', handleChange);
      document.removeEventListener('keydown', handleEscape);
    };
  }, [handleFullscreen]);

  const handleExportImage = async (options: { format: 'png' | 'jpg' | 'svg'; quality?: number; width: number; height: number; useCurrentCanvas: boolean }) => {
    const { format, quality = 0.9, width, height, useCurrentCanvas } = options;
    const request = ++exportRequest.current;
    exportRuntime.current?.destroy();
    const runtime = new InteractiveGpuRuntime('canvas');
    exportRuntime.current = runtime;
    const isCurrent = () => exportRequest.current === request;
    setExporting(true);
    try {
      const currentCanvas = document.querySelector<HTMLCanvasElement>('canvas[data-active-renderer="true"]');
      if (!currentCanvas) throw new Error('The displayed canvas is unavailable.');
      if (useCurrentCanvas && tilingState.currentTiling === 'penrose' &&
          tilingState.patternParams.penroseType !== 'P1' && !currentCanvas.dataset.compositeRenderer) {
        throw new Error('A complete P2/P3 frame has not been displayed yet.');
      }
      const displayed = useCurrentCanvas && currentCanvas.dataset.compositeRenderer
        ? displayedPenroseFrame.current : null;
      if (useCurrentCanvas && currentCanvas.dataset.compositeRenderer && !displayed) {
        throw new Error('The displayed P2/P3 frame is unavailable.');
      }
      const frame = displayed?.frame ?? currentFrame();
      const isPenrose = frame.currentTiling === 'penrose' && frame.patternParams.penroseType !== 'P1';
      const currentTilingDef = getTiling(frame.currentTiling);
      const timestamp = new Date().toISOString().slice(0, 19).replace(/:/g, '-');
      const filename = `tessella-${currentTilingDef?.name || frame.currentTiling}-${timestamp}`;
      let blob: Blob;
      if (format === 'svg') {
        let svg: string | null;
        if (isPenrose) {
          const scene = displayed?.scene ?? await runtime.prepareCanvasScene('penrose', frame, width, height);
          if (!isCurrent()) return;
          if (!scene) throw new Error('Export geometry is unavailable.');
          svg = await renderPenroseSvg(scene, frame, width, height,
            displayed?.width ?? width, displayed?.height ?? height, isCurrent);
        } else {
          const rect = currentCanvas.getBoundingClientRect();
          svg = await renderTilingSvg(frame.currentTiling, frame, width, height,
            useCurrentCanvas ? rect.width : width, useCurrentCanvas ? rect.height : height,
            useCurrentCanvas && !frame.motion.rotate && frame.motion.colors === 'off' ? 0.75 : 0);
        }
        if (!isCurrent()) return;
        if (svg === null) throw new Error('SVG export was interrupted.');
        blob = new Blob([svg], { type: 'image/svg+xml' });
      } else {
        const exportCanvas = document.createElement('canvas');
        exportCanvas.width = width;
        exportCanvas.height = height;
        const ctx = exportCanvas.getContext('2d');
        if (!ctx || exportCanvas.width !== width || exportCanvas.height !== height) {
          throw new Error('The export canvas is unavailable at the requested size.');
        }
        if (useCurrentCanvas && currentCanvas.getAttribute('aria-hidden') !== 'true') {
          ctx.drawImage(currentCanvas, 0, 0);
        } else if (isPenrose) {
          const scene = await runtime.prepareCanvasScene('penrose', frame, width, height);
          if (!isCurrent()) return;
          if (!scene) throw new Error('Export geometry is unavailable.');
          const rendered = await new TilingRenderer(ctx, width, height).renderGeometryAsync(scene, frame, isCurrent);
          if (!isCurrent()) return;
          if (!rendered) throw new Error('Image export was interrupted.');
        } else if (useCurrentCanvas) {
          const rect = currentCanvas.getBoundingClientRect();
          if (!rect.width || !rect.height) throw new Error('The displayed canvas has no size.');
          ctx.setTransform(width / rect.width, 0, 0, height / rect.height, 0, 0);
          await new TilingRenderer(ctx, rect.width, rect.height).renderTilingAsync(frame.currentTiling, frame);
        } else {
          await new TilingRenderer(ctx, width, height).renderTilingAsync(frame.currentTiling, frame);
        }
        const mimeType = format === 'png' ? 'image/png' : 'image/jpeg';
        const encoded = await new Promise<Blob | null>((resolve) => exportCanvas.toBlob(resolve, mimeType, quality));
        if (!isCurrent()) return;
        if (!encoded) throw new Error('The browser could not encode the export image.');
        blob = encoded;
      }
      if (!isCurrent()) return;
      const link = document.createElement('a');
      const url = URL.createObjectURL(blob);
      link.download = `${filename}.${format}`;
      link.href = url;
      link.click();
      URL.revokeObjectURL(url);
    } catch (error) {
      if (isCurrent()) toast({
        variant: 'destructive',
        title: 'Export failed',
        description: error instanceof Error ? error.message : String(error),
      });
    } finally {
      runtime.destroy();
      if (isCurrent()) {
        exportRuntime.current = null;
        setExporting(false);
      }
    }
  };

  const handleResetView = () => {
    updateTilingState({
      zoomLevel: 1.0,
      panX: 0,
      panY: 0,
      rotation: 0
    });
  };

  const handleRandomize = () => {
    updateTilingState(randomizeTiling(tilingState));
  };

  const toggleSidebar = () => {
    setSidebarCollapsed(!sidebarCollapsed);
  };

  const currentTilingDef = getTiling(tilingState.currentTiling);
  const themeControl = (
    <label className="flex items-center gap-2">
      <span className="sr-only">Appearance</span>
      <select
        aria-label="Appearance"
        value={preference}
        onChange={(event) => {
          const value = event.target.value;
          if (value === 'system' || value === 'light' || value === 'dark') changePreference(value);
        }}
        className="h-9 max-w-full min-w-0 rounded-md border border-input bg-background px-2 text-xs text-foreground focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
      >
        <option value="system">System theme</option>
        <option value="light">Light theme</option>
        <option value="dark">Dark theme</option>
      </select>
    </label>
  );
  const sidebarContent = (
    <>
      <div className="tessella-tiling-selector">
        <TilingSidebar currentTiling={tilingState.currentTiling} onTilingSelect={handleTilingSelect} />
      </div>
      <div className="tessella-pattern-controls">
        <PatternControls tilingState={tilingState} onStateChange={updateTilingState} />
      </div>
      <div className="tessella-tiling-controls">
        <TilingControls
          tilingState={tilingState}
          onStateChange={updateTilingState}
          onExportImage={handleExportImage}
          onResetView={handleResetView}
          onRandomize={handleRandomize}
          onCopyLink={handleCopyLink}
          playing={playing}
          displayedPhase={displayedPhase}
          onMotionChange={updateMotion}
          onPlayingChange={changePlaying}
          onRotationCenterChange={changeRotationCenter}
        />
      </div>
    </>
  );

  return (
    <div className="tessella-app h-screen h-[100dvh] bg-background flex flex-col">
      {exporting && <div role="status" className="fixed bottom-4 right-4 z-50 rounded bg-card p-2 text-sm shadow">
        Preparing export…
        <Button variant="outline" size="sm" onClick={() => {
          exportRequest.current++;
          exportRuntime.current?.destroy();
          exportRuntime.current = null;
          setExporting(false);
          toast({ title: 'Export cancelled' });
        }}>Cancel export</Button>
      </div>}
      {benchmarkMode && <GpuBenchmark />}
      {parityMode && <GpuParity />}
      <header className="tessella-header relative z-50 flex-shrink-0 border-b border-border bg-card">
        <div className="tessella-header-content relative mx-auto flex max-w-full items-center gap-3 px-2 py-2 sm:px-4 lg:px-6">
          <div className="tessella-logo flex shrink-0 items-center gap-2 sm:gap-3">
            {isMobile ? (
              <Button
                ref={mobileControlsButtonRef}
                variant="outline"
                size="sm"
                onClick={() => setMobileControlsOpen(true)}
                aria-haspopup="dialog"
                aria-expanded={mobileControlsOpen}
                className="header-controls-button"
              >
                <Menu className="h-4 w-4" />
                Controls
              </Button>
            ) : (
              <Button
                ref={desktopSidebarButtonRef}
                variant="ghost"
                size="sm"
                onClick={toggleSidebar}
                className="sidebar-toggle-btn text-muted-foreground hover:text-primary p-2"
                title={sidebarCollapsed ? 'Show Sidebar' : 'Hide Sidebar'}
                aria-label={sidebarCollapsed ? 'Show Sidebar' : 'Hide Sidebar'}
                aria-expanded={!sidebarCollapsed}
              >
                {sidebarCollapsed ? <Menu className="h-5 w-5" /> : <X className="h-5 w-5" />}
              </Button>
            )}
            <img
              src={`${import.meta.env.BASE_URL}tessella-mark.svg`}
              alt=""
              className="h-8 w-8 shrink-0 object-contain dark:hidden sm:h-9 sm:w-9"
            />
            <img
              src={`${import.meta.env.BASE_URL}tessella-mark-dark.svg`}
              alt=""
              className="hidden h-8 w-8 shrink-0 object-contain dark:block sm:h-9 sm:w-9"
            />
            <div>
              <h1 className={isMobile ? 'sr-only' : 'font-display text-xl leading-none text-foreground sm:text-2xl'}>
                Tessella
              </h1>
              <p className={`mt-1 font-mono text-[9px] uppercase tracking-[0.16em] text-muted-foreground ${isMobile ? 'hidden' : ''}`}>
                A tiling atlas
              </p>
            </div>
          </div>

          <div className="tessella-header-tiling min-w-0 flex-1">
            <h2 className="font-display text-lg leading-tight text-foreground sm:text-xl">
              {currentTilingDef?.name || 'Unknown Tiling'}
            </h2>
            <p className="text-xs text-muted-foreground sm:text-sm">
              {currentTilingDef.periodic ? 'Vertex configuration' : 'Pattern family'}:{' '}
              {tilingState.currentTiling === 'truncated-square' && tilingState.patternParams.truncationLevel === 0
                ? '4.4.4.4'
                : currentTilingDef.notation}
            </p>
            {canvasState.rendererFallback && (
              <span role="status" className="text-xs text-destructive">
                {canvasState.renderer.toUpperCase()} fallback
              </span>
            )}
          </div>

          <div
            ref={headerActionsRef}
            className="tessella-header-actions"
            data-open={headerActionsOpen}
          >
            <Button
              ref={headerActionsButtonRef}
              variant="outline"
              size="icon"
              aria-label="More actions"
              aria-expanded={headerActionsOpen}
              aria-controls="header-actions-menu"
              title="More actions"
              onClick={() => setHeaderActionsOpen((open) => !open)}
            >
              <MoreHorizontal className="h-5 w-5" />
            </Button>
            <div id="header-actions-menu" className="atlas-actions">
              <Button variant="outline" size="sm" asChild><Link href="/e8">E8 explorer</Link></Button>
              {themeControl}
              <TilingAbout tilingState={tilingState} />
              <LearningGuide />
              <TilingInspector tilingState={tilingState} />
              <DiagnosticsDialog>
                <DialogTrigger asChild>
                  <Button variant="outline" size="sm">Diagnostics</Button>
                </DialogTrigger>
                <DialogContent className="max-h-[90vh] overflow-y-auto">
                  <DialogHeader>
                    <DialogTitle>Renderer diagnostics</DialogTitle>
                    <DialogDescription>Renderer selection and performance details for the current view.</DialogDescription>
                  </DialogHeader>
                  <div className="space-y-4 text-sm">
                    <label className="flex items-center gap-3">
                      <span>Renderer</span>
                      <select
                        aria-label="Renderer"
                        value={rendererSelection}
                        onChange={(event) => changeRenderer(event.target.value as RendererSelection)}
                        className="h-9 rounded-md border border-border bg-card px-2 font-mono text-xs uppercase"
                      >
                        <option value="auto">Auto</option>
                        <option value="webgpu">WebGPU</option>
                        <option value="webgl2">WebGL2</option>
                        <option value="canvas">Canvas</option>
                      </select>
                    </label>
                    <dl className="grid grid-cols-[auto_1fr] gap-x-4 gap-y-2">
                      <dt className="text-muted-foreground">Actual renderer</dt>
                      <dd className="font-mono uppercase">{canvasState.renderer}</dd>
                      {canvasState.buildTime !== undefined && <>
                        <dt className="text-muted-foreground">Last geometry build and transfer</dt>
                        <dd className="font-mono">{canvasState.geometryBuildTime === undefined ? 'Unavailable' : `${Math.round(canvasState.geometryBuildTime)} ms`}</dd>
                        <dt className="text-muted-foreground">Frame elapsed (includes preparation)</dt>
                        <dd className="font-mono">{canvasState.frameTime === undefined ? 'Unavailable' : `${Math.round(canvasState.frameTime)} ms`}</dd>
                        <dt className="text-muted-foreground">Preparation (includes GPU capture when used)</dt>
                        <dd className="font-mono">{Math.round(canvasState.buildTime)} ms</dd>
                      </>}
                      <dt className="text-muted-foreground">Tile count</dt>
                      <dd className="font-mono">{canvasState.tileCountAvailable ? canvasState.tileCount.toLocaleString() : 'Unavailable'}</dd>
                      <dt className="text-muted-foreground">{canvasState.buildTime !== undefined ? 'Canvas composition' : 'Render time'}</dt>
                      <dd className="font-mono">{Math.round(canvasState.renderTime)} ms</dd>
                      <dt className="text-muted-foreground">Frame rate</dt>
                      <dd className="fps-value font-mono">{canvasState.fps === 0 ? 'Idle' : `${canvasState.fps} FPS`}</dd>
                      <dt className="text-muted-foreground">Display scale</dt>
                      <dd className="font-mono">{window.devicePixelRatio.toFixed(2)}×</dd>
                      <dt className="text-muted-foreground">Canvas pixels</dt>
                      <dd className="font-mono">{canvasState.width} × {canvasState.height}</dd>
                      <dt className="text-muted-foreground">GPU</dt>
                      <dd className="break-words font-mono text-xs">{canvasState.rendererDetail ?? 'Canvas 2D'}</dd>
                      <dt className="text-muted-foreground">Smoothing</dt>
                      <dd>
                        {canvasState.renderer === 'webgpu'
                          ? '4× MSAA (standard renderer); compute renderer: off'
                          : canvasState.renderer === 'webgl2' ? 'requested' : 'on'}
                      </dd>
                      {canvasState.rendererFallback && (
                        <>
                          <dt className="text-muted-foreground">Fallback</dt>
                          <dd className="break-words text-xs">{canvasState.rendererFallback}</dd>
                        </>
                      )}
                    </dl>
                    {import.meta.env.DEV && (
                      <section className="space-y-2 border-t border-border pt-4">
                        <h3 className="font-medium">Local performance capture</h3>
                        <p className="text-muted-foreground">
                          Records this session for up to 60 seconds and saves a local report. GPU timings are sampled when supported.
                        </p>
                        <div className="flex flex-wrap gap-2">
                          {capture.status === 'recording' ? (
                            <Button variant="outline" size="sm" onClick={() => void performanceCapture.stop()}>Stop capture</Button>
                          ) : (
                            <Button variant="outline" size="sm" onClick={startCapture} disabled={capture.status === 'saving'}>Start capture</Button>
                          )}
                          <Button variant="outline" size="sm" onClick={captureStartup} disabled={capture.status === 'recording' || capture.status === 'saving'}>
                            Capture next startup
                          </Button>
                          {capture.report && <Button variant="outline" size="sm" onClick={downloadCapture}>Download report</Button>}
                        </div>
                        <p role="status" className="break-words text-xs">
                          {capture.status === 'recording' && 'Recording; stop manually or wait for automatic stop.'}
                          {capture.status === 'saving' && 'Saving report…'}
                          {capture.status === 'saved' && `Saved: ${capture.path}`}
                          {capture.status === 'error' && `Could not save: ${capture.error}. Download the report instead.`}
                        </p>
                      </section>
                    )}
                  </div>
                </DialogContent>
              </DiagnosticsDialog>
            </div>
          </div>
        </div>
      </header>

      <div className="tessella-layout flex flex-1 min-h-0">
        {/* Sidebar */}
        {!isMobile && <aside
          ref={sidebarRef}
          aria-hidden={sidebarCollapsed}
          className={`tessella-sidebar bg-card shadow-sm border-r border-border flex flex-col overflow-y-auto flex-shrink-0 transition-all duration-300 ease-in-out ${
            sidebarCollapsed
              ? '-ml-64 sm:-ml-72 lg:-ml-80 w-64 sm:w-72 lg:w-80'
              : 'ml-0 w-64 sm:w-72 lg:w-80'
          }`}
          style={{ minWidth: sidebarCollapsed ? '0' : '16rem' }}
        >
          {sidebarContent}
        </aside>}
        {isMobile && (
          <Dialog.Root open={mobileControlsOpen} onOpenChange={setMobileControlsOpen}>
            <Dialog.Portal>
              <Dialog.Overlay className="fixed inset-0 z-50" />
              <Dialog.Content
                aria-describedby={undefined}
                className="fixed inset-y-0 left-0 z-50 w-[min(280px,calc(100vw-48px))] overflow-y-auto bg-card shadow-lg"
                onCloseAutoFocus={(event) => {
                  event.preventDefault();
                  if (window.matchMedia('(max-width: 639px)').matches) {
                    mobileControlsButtonRef.current?.focus();
                  } else {
                    desktopSidebarButtonRef.current?.focus();
                  }
                }}
              >
                <div className="sticky top-0 z-10 flex items-center justify-between border-b border-border bg-card px-3 py-2">
                  <Dialog.Title className="font-semibold text-foreground">Controls</Dialog.Title>
                  <Dialog.Close asChild>
                    <Button variant="ghost" size="sm" aria-label="Close controls">
                      <X className="h-5 w-5" />
                    </Button>
                  </Dialog.Close>
                </div>
                {sidebarContent}
              </Dialog.Content>
            </Dialog.Portal>
          </Dialog.Root>
        )}

        {/* Main Content */}
        <main className="tessella-main flex-1 flex flex-col min-w-0 min-h-0">
          <div className="atlas-spread">
            <div className="atlas-plate">
              <div ref={canvasWrapperRef} className="tessella-canvas-wrapper flex-1 flex flex-col min-w-0 min-h-0">
                <TilingCanvas
                  tilingState={tilingState}
                  onStateChange={updateTilingState}
                  onCanvasStateChange={handleCanvasStateChange}
                  onDisplayedPenroseFrame={rememberPenroseFrame}
                  playing={playing}
                  animationPhaseRef={animationPhaseRef}
                  onAnimationPhase={setDisplayedPhase}
                  onAnimationError={handleAnimationError}
                  rendererSelection={rendererSelection}
                  isFullscreen={isFullscreen}
                  fullscreenError={fullscreenError}
                  onToggleFullscreen={handleFullscreen}
                  fullscreenButtonRef={fullscreenButtonRef}
                />
              </div>
              <div className="atlas-plate-caption" aria-hidden="true">
                <span>Drag to explore / scroll to zoom</span>
              </div>
            </div>
          </div>
        </main>
      </div>

      {/* PWA Install Prompt */}
      <PWAInstallPrompt />
    </div>
  );
}
