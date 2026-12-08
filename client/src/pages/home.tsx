import { useCallback, useEffect, useRef, useState } from 'react';
import { TilingCanvas } from '@/components/tiling-canvas';
import { TilingSidebar } from '@/components/tiling-sidebar';
import { TilingControls } from '@/components/tiling-controls';
import { PatternControls } from '@/components/pattern-controls';
import { TilingAbout } from '@/components/tiling-about';
import { TilingInspector } from '@/components/tiling-inspector';
import { PWAInstallPrompt } from '@/components/pwa-install-prompt';
import { TilingState, TilingType, CanvasState, MotionSettings, AnimationPhases } from '@/types/tiling';
import { Button } from '@/components/ui/button';
import * as Dialog from '@radix-ui/react-dialog';
import { Info, MousePointer, Maximize, Menu, X } from 'lucide-react';
import tessellationBg from '@assets/tessella_header.webp';
import tessellaLogo from '@assets/android-icon-96x96.png';
import { getTiling } from '@/lib/tilings';
import { readPermalink, writePermalink } from '@/lib/permalink';
import { toast } from '@/hooks/use-toast';
import { randomizeTiling } from '@/lib/randomize';
import { renderTilingSvg } from '@/lib/tiling-svg';
import { GpuBenchmark } from '@/components/gpu-benchmark';
import { GpuParity } from '@/components/gpu-parity';
import {
  readRendererSelection,
  rememberRendererSelection,
  RendererSelection,
} from '@/lib/gpu-runtime';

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
  const [mousePos, setMousePos] = useState({ x: 0, y: 0 });
  const [sidebarCollapsed, setSidebarCollapsed] = useState(false);
  const [isMobile, setIsMobile] = useState(() => window.matchMedia('(max-width: 639px)').matches);
  const [mobileControlsOpen, setMobileControlsOpen] = useState(false);
  const [statusExpanded, setStatusExpanded] = useState(false);
  const [rendererDetailsOpen, setRendererDetailsOpen] = useState(false);
  const [isFullscreen, setIsFullscreen] = useState(false);
  const [fullscreenError, setFullscreenError] = useState<string | null>(null);
  const [rendererSelection, setRendererSelection] = useState<RendererSelection>(
    () => readRendererSelection(),
  );
  const canvasWrapperRef = useRef<HTMLDivElement>(null);
  const sidebarRef = useRef<HTMLElement>(null);
  const mobileControlsButtonRef = useRef<HTMLButtonElement>(null);
  const desktopSidebarButtonRef = useRef<HTMLButtonElement>(null);
  const fullscreenButtonRef = useRef<HTMLButtonElement>(null);
  const wasFullscreenRef = useRef(false);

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
    const url = writePermalink(new URL(window.location.href), currentFrame());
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
    const url = new URL(window.location.href);
    if (selection === 'auto') url.searchParams.delete('renderer');
    else url.searchParams.set('renderer', selection);
    window.history.replaceState(window.history.state, '', url);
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
    newMousePos: { x: number; y: number },
  ) => {
    setCanvasState((previous) =>
      JSON.stringify(previous) === JSON.stringify(newCanvasState)
        ? previous
        : newCanvasState
    );
    setMousePos((previous) =>
      previous.x === newMousePos.x && previous.y === newMousePos.y
        ? previous
        : newMousePos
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
    const currentCanvas = document.querySelector<HTMLCanvasElement>('canvas[data-active-renderer="true"]');
    if (!currentCanvas) return;

    const currentTilingDef = getTiling(tilingState.currentTiling);
    const frame = currentFrame();
    const timestamp = new Date().toISOString().slice(0, 19).replace(/:/g, '-');
    const filename = `tessella-${currentTilingDef?.name || tilingState.currentTiling}-${timestamp}`;

    if (format === 'svg') {
      // For SVG export, create vector version
      await exportAsSVG(filename, width, height, useCurrentCanvas, frame);
    } else {
      // Create a new canvas at the specified dimensions
      const exportCanvas = document.createElement('canvas');
      exportCanvas.width = width;
      exportCanvas.height = height;
      const exportCtx = exportCanvas.getContext('2d');
      if (!exportCtx) return;

      // Render the tiling at the export dimensions and wait for completion
      if (useCurrentCanvas) {
        exportCtx.drawImage(currentCanvas, 0, 0);
      } else {
        await renderTilingForExport(exportCtx, width, height, frame);
      }

      // Download the image
      const mimeType = format === 'png' ? 'image/png' : 'image/jpeg';
      const link = document.createElement('a');
      link.download = `${filename}.${format}`;
      link.href = exportCanvas.toDataURL(mimeType, quality);
      link.click();
    }
  };

  const renderTilingForExport = async (ctx: CanvasRenderingContext2D, width: number, height: number, frame: TilingState) => {
    // Import the TilingRenderer class to render at custom dimensions
    const { TilingRenderer } = await import('@/lib/tiling-algorithms');
    const renderer = new TilingRenderer(ctx, width, height);
    renderer.renderTiling(
      frame.currentTiling,
      frame
    );
  };

  const exportAsSVG = async (filename: string, width: number, height: number, useCurrentCanvas: boolean, frame: TilingState) => {
    const canvas = document.querySelector<HTMLCanvasElement>('canvas[data-active-renderer="true"]');
    if (!canvas) return;
    const rect = canvas.getBoundingClientRect();
    const svgString = renderTilingSvg(frame.currentTiling, frame, width, height,
      useCurrentCanvas ? rect.width : width,
      useCurrentCanvas ? rect.height : height,
      useCurrentCanvas && !frame.motion.rotate && frame.motion.colors === 'off' ? 0.75 : 0);
    const blob = new Blob([svgString], { type: 'image/svg+xml' });
    const link = document.createElement('a');
    link.download = `${filename}.svg`;
    link.href = URL.createObjectURL(blob);
    link.click();
    URL.revokeObjectURL(link.href);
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
        />
      </div>
    </>
  );

  return (
    <div className="tessella-app h-screen h-[100dvh] bg-gray-50 flex flex-col">
      {benchmarkMode && <GpuBenchmark />}
      {parityMode && <GpuParity />}
      {/* Header */}
      {!isMobile && <header
        className="tessella-header shadow-sm border-b border-gray-200 z-50 relative overflow-hidden flex-shrink-0"
        style={{
          backgroundImage: `url(${tessellationBg})`,
          backgroundSize: 'cover',
          backgroundPosition: 'center',
          backgroundRepeat: 'no-repeat'
        }}
      >
        <div className="absolute inset-0 bg-white/80 backdrop-blur-sm"></div>
        <div className="tessella-header-content max-w-full mx-auto px-4 sm:px-6 lg:px-8 relative z-10">
          <div className="flex justify-between items-center h-16">
            <div className="tessella-logo flex flex-wrap items-center gap-x-3 gap-y-2">
              <Button
                ref={desktopSidebarButtonRef}
                variant="ghost"
                size="sm"
                onClick={toggleSidebar}
                className="sidebar-toggle-btn text-gray-500 hover:text-primary-material p-2"
                title={sidebarCollapsed ? "Show Sidebar" : "Hide Sidebar"}
                aria-label={sidebarCollapsed ? "Show Sidebar" : "Hide Sidebar"}
                aria-expanded={!sidebarCollapsed}
              >
                {sidebarCollapsed ? <Menu className="h-5 w-5" /> : <X className="h-5 w-5" />}
              </Button>
              <div className="w-8 h-8 rounded-lg overflow-hidden flex items-center justify-center">
                <img 
                  src={tessellaLogo} 
                  alt="Tessella Logo" 
                  className="w-8 h-8 object-contain"
                />
              </div>
              <h1 className="text-xl font-medium text-gray-900">Tessella</h1>
            </div>
          </div>
        </div>
      </header>}

      <div className="tessella-layout flex flex-1 min-h-0">
        {/* Sidebar */}
        {!isMobile && <aside
          ref={sidebarRef}
          aria-hidden={sidebarCollapsed}
          className={`tessella-sidebar bg-white shadow-sm border-r border-gray-200 flex flex-col overflow-y-auto flex-shrink-0 transition-all duration-300 ease-in-out ${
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
                className="fixed inset-y-0 left-0 z-50 w-[min(280px,calc(100vw-64px))] overflow-y-auto bg-white shadow-lg"
                onCloseAutoFocus={(event) => {
                  event.preventDefault();
                  if (window.matchMedia('(max-width: 639px)').matches) {
                    mobileControlsButtonRef.current?.focus();
                  } else {
                    desktopSidebarButtonRef.current?.focus();
                  }
                }}
              >
                <div className="sticky top-0 z-10 flex items-center justify-between border-b border-gray-200 bg-white px-3 py-2">
                  <Dialog.Title className="font-semibold text-gray-900">Controls</Dialog.Title>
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
          {isMobile && <h1 className="sr-only">Tessella</h1>}
          {/* Toolbar */}
          <div className="tessella-toolbar bg-white border-b border-gray-200 p-2 sm:p-4 flex flex-wrap gap-2 items-center justify-between">
            {isMobile && (
              <Button
                ref={mobileControlsButtonRef}
                variant="outline"
                size="sm"
                onClick={() => setMobileControlsOpen(true)}
                aria-haspopup="dialog"
                aria-expanded={mobileControlsOpen}
                className="order-1"
              >
                <Menu className="h-4 w-4 mr-2" />
                Controls
              </Button>
            )}
            <div className="tessella-tiling-info order-3 sm:order-none flex flex-1 basis-full sm:basis-auto flex-wrap items-center gap-x-4 min-w-0">
              <h2 className="text-lg font-medium text-gray-900">
                {currentTilingDef?.name || 'Unknown Tiling'}
              </h2>
              <div className="text-sm text-gray-500">
                {currentTilingDef.periodic ? 'Vertex configuration' : 'Pattern family'}:{' '}
                {tilingState.currentTiling === 'truncated-square' && tilingState.patternParams.truncationLevel === 0
                  ? '4.4.4.4'
                  : currentTilingDef.notation}
              </div>
            </div>
            
            <div className="order-2 sm:order-none flex flex-wrap items-center gap-2 sm:gap-3">
              <TilingAbout tilingState={tilingState} />
              <TilingInspector tilingState={tilingState} />
            </div>
          </div>

          {/* Canvas */}
          <div ref={canvasWrapperRef} className="tessella-canvas-wrapper flex-1 flex flex-col min-w-0 min-h-0">
            <TilingCanvas
              tilingState={tilingState}
              onStateChange={updateTilingState}
              onCanvasStateChange={handleCanvasStateChange}
              playing={playing}
              animationPhaseRef={animationPhaseRef}
              onAnimationPhase={setDisplayedPhase}
              onAnimationError={handleAnimationError}
              rendererSelection={rendererSelection}
              isFullscreen={isFullscreen}
              fullscreenError={fullscreenError}
              onToggleFullscreen={handleFullscreen}
            />
          </div>
        </main>
      </div>

      {/* Canvas Status Bar - Responsive positioning and layout */}
      <div 
        className={`canvas-status-bar fixed bottom-4 z-50 pointer-events-none right-0 justify-center flex px-4 transition-all duration-300 ease-in-out ${
          sidebarCollapsed ? 'left-0' : 'left-0 sm:left-72 lg:left-80'
        }`}
      >
        {rendererDetailsOpen && (
          <aside
            id="renderer-details"
            aria-label="Renderer details"
            className="pointer-events-auto absolute bottom-full left-1/2 mb-2 w-[min(24rem,calc(100vw-2rem))] -translate-x-1/2 rounded-lg border border-gray-200 bg-white p-4 text-sm shadow-lg"
          >
            <div className="mb-3 flex items-center justify-between">
              <h3 className="font-medium text-gray-900">Renderer details</h3>
              <Button
                variant="ghost"
                size="icon"
                className="h-7 w-7"
                aria-label="Close renderer details"
                onClick={() => setRendererDetailsOpen(false)}
              >
                <X className="h-4 w-4" />
              </Button>
            </div>
            <dl className="grid grid-cols-[auto_1fr] gap-x-4 gap-y-2">
              <dt className="text-gray-500">Selected</dt>
              <dd className="font-mono uppercase">{rendererSelection}</dd>
              <dt className="text-gray-500">Actual</dt>
              <dd className="font-mono uppercase">{canvasState.renderer}</dd>
              <dt className="text-gray-500">Display scale</dt>
              <dd className="font-mono">{window.devicePixelRatio.toFixed(2)}×</dd>
              <dt className="text-gray-500">Canvas pixels</dt>
              <dd className="font-mono">{canvasState.width} × {canvasState.height}</dd>
              <dt className="text-gray-500">GPU</dt>
              <dd className="break-words font-mono text-xs">{canvasState.rendererDetail ?? 'Canvas 2D'}</dd>
              <dt className="text-gray-500">Smoothing</dt>
              <dd>
                {canvasState.renderer === 'webgpu'
                  ? '4× MSAA (standard renderer); compute renderer: off'
                  : canvasState.renderer === 'webgl2' ? 'requested' : 'on'}
              </dd>
              {canvasState.rendererFallback && (
                <>
                  <dt className="text-gray-500">Fallback</dt>
                  <dd className="break-words text-xs">{canvasState.rendererFallback}</dd>
                </>
              )}
            </dl>
          </aside>
        )}
        <div className="status-bar-content max-w-full bg-white/90 backdrop-blur-sm rounded-lg shadow-md border border-gray-200 p-2 pointer-events-auto">
          <div className="status-bar-inner flex min-w-0 items-center text-sm">
            <Button
              variant="ghost"
              size="sm"
              className="sm:hidden"
              aria-expanded={statusExpanded}
              aria-controls="canvas-status-details"
              onClick={() => setStatusExpanded((expanded) => !expanded)}
            >
              {statusExpanded ? 'Hide status' : 'Status'}
            </Button>
            <div id="canvas-status-details" className={`${statusExpanded ? 'flex' : 'hidden'} min-w-0 overflow-x-auto sm:flex items-center whitespace-nowrap divide-x divide-gray-200`}>
              <div className="status-primary-section flex items-center gap-3 px-3">
                <span className="coordinates-display text-gray-600 flex items-center">
                  <MousePointer className="h-3 w-3 mr-1.5" />
                  <span className="coordinate-values font-mono">x: {mousePos.x}, y: {mousePos.y}</span>
                </span>
                <span className="scale-display text-gray-600 flex items-center">
                  <span className="mr-1">Scale:</span>
                  <span className="scale-value font-mono">{Math.round(tilingState.zoomLevel * 100)}%</span>
                </span>
              </div>
              <div className="status-secondary-section flex items-center gap-3 px-3">
                <span className="render-time-display text-gray-600 flex items-center">
                  <span className="mr-1">Render:</span>
                  <span className="render-time-value font-mono">{Math.round(canvasState.renderTime)}ms</span>
                </span>
                <label className="flex items-center gap-1.5 text-gray-600">
                  <span className="sr-only">Renderer</span>
                  <select
                    aria-label="Renderer"
                    value={rendererSelection}
                    onChange={(event) => changeRenderer(event.target.value as RendererSelection)}
                    className="h-8 rounded-md border border-gray-200 bg-white px-2 font-mono text-xs uppercase"
                  >
                    <option value="auto">Auto</option>
                    <option value="webgpu">WebGPU</option>
                    <option value="webgl2">WebGL2</option>
                    <option value="canvas">Canvas</option>
                  </select>
                  {(
                    canvasState.rendererFallback ||
                    (rendererSelection === 'auto' && canvasState.renderer !== 'webgpu')
                  ) && (
                    <span className="font-mono text-[10px] text-gray-500">
                      {canvasState.rendererFallback ? `${canvasState.renderer} fallback` : canvasState.renderer}
                    </span>
                  )}
                </label>
                <span className="fps-display text-gray-600 flex items-center">
                  <span className={`fps-indicator w-2 h-2 rounded-full mr-1.5 ${
                    canvasState.fps === 0 ? 'bg-gray-400' : 'bg-green-500'
                  }`}></span>
                  <span className="fps-value font-mono">
                    {canvasState.fps === 0 ? 'Idle' : `${canvasState.fps} FPS`}
                  </span>
                </span>
              </div>
            </div>
            <Button
              variant="ghost"
              size="icon"
              className="ml-1 h-8 w-8 flex-shrink-0"
              aria-label="Renderer details"
              aria-expanded={rendererDetailsOpen}
              aria-controls="renderer-details"
              onClick={() => setRendererDetailsOpen((open) => !open)}
            >
              <Info className="h-4 w-4" />
            </Button>
            <Button
              ref={fullscreenButtonRef}
              variant="ghost"
              size="sm"
              onClick={handleFullscreen}
              className="fullscreen-btn ml-2 text-primary hover:text-primary-dark flex-shrink-0"
              title="Toggle Fullscreen"
              aria-label="Toggle Fullscreen"
            >
              <Maximize className="h-4 w-4" />
            </Button>
          </div>
        </div>
      </div>

      {/* PWA Install Prompt */}
      <PWAInstallPrompt />
    </div>
  );
}
