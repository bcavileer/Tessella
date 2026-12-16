import { CanvasState } from './canvas-state';
import { TilingState } from '@/tilings/scene/state';
import { setGeometryObserver } from '@/tilings/scene/visible-geometry';
import { gpuExperiments } from './gpu/experiments';

const CAPTURE_MS = 60_000;
const CHECKPOINT_MS = 10_000;
const MAX_SAMPLES = 16384;
const MAX_EVENTS = 2048;
const PENDING_REPORT_KEY = 'tessella.performance.pending';
const PENDING_CAPTURE_KEY = 'tessella.performance.pending.capture';
const GAP_THRESHOLDS_MS = [33.34, 50, 100, 250];

export interface CaptureEvent {
  atMs: number;
  kind: string;
  durationMs?: number;
  detail?: Record<string, string | number | boolean | null>;
}

interface TimingSummary {
  count: number;
  truncated: number;
  p50Ms: number | null;
  p95Ms: number | null;
  p99Ms: number | null;
  maxMs: number | null;
  overMs: Record<string, number>;
}

export interface CaptureReport {
  schema: 1;
  kind: 'tessella-interactive-performance';
  startedAt: string;
  durationMs: number;
  stopReason: 'manual' | 'timeout' | 'navigation' | 'checkpoint';
  mode: 'interactive' | 'startup';
  timingBoundary: string;
  environment: { userAgent: string; devicePixelRatio: number; appVersion: string; build: 'development' };
  limitations: string[];
  capabilities: { longTasks: boolean; gpuTimestamp: string };
  intervals: { callbacks: TimingSummary; submissions: TimingSummary };
  drawCpu: TimingSummary;
  events: CaptureEvent[];
  droppedEvents: number;
  gpuSamples: { recorded: number; skipped: number; unsupported: number; failed: number; incomplete: number };
}

type CaptureStatus = 'idle' | 'recording' | 'saving' | 'saved' | 'error';
export interface CaptureState {
  status: CaptureStatus;
  path: string | null;
  error: string | null;
  report: CaptureReport | null;
}

function summary(values: number[], truncated: number): TimingSummary {
  const sorted = [...values].sort((a, b) => a - b);
  const percentile = (fraction: number) => sorted.length
    ? sorted[Math.min(sorted.length - 1, Math.ceil(sorted.length * fraction) - 1)]
    : null;
  return {
    count: values.length,
    truncated,
    p50Ms: percentile(0.5),
    p95Ms: percentile(0.95),
    p99Ms: percentile(0.99),
    maxMs: sorted.at(-1) ?? null,
    overMs: Object.fromEntries(GAP_THRESHOLDS_MS.map((threshold) => [
      String(threshold), values.filter((value) => value > threshold).length,
    ])),
  };
}

class PerformanceCapture {
  private current: CaptureState = { status: 'idle', path: null, error: null, report: null };
  private listeners = new Set<() => void>();
  private startEpoch = 0;
  private startedAt = '';
  private mode: CaptureReport['mode'] = 'interactive';
  private timer: number | null = null;
  private checkpointTimer: number | null = null;
  private checkpointInFlight: Promise<void> | null = null;
  private captureId: string | null = null;
  private observer: PerformanceObserver | null = null;
  private callbacks: number[] = [];
  private submissions: number[] = [];
  private draws: number[] = [];
  private callbackDropped = 0;
  private submissionDropped = 0;
  private drawDropped = 0;
  private lastCallback: number | null = null;
  private lastSubmission: number | null = null;
  private events: CaptureEvent[] = [];
  private droppedEvents = 0;
  private longTasks = false;
  private gpuTimestamp = 'not observed';
  private gpuRecorded = 0;
  private gpuSkipped = 0;
  private gpuUnsupported = 0;
  private gpuFailed = 0;
  private gpuPending = 0;
  private session = 0;
  private lastContext = '';

  subscribe = (listener: () => void): (() => void) => {
    this.listeners.add(listener);
    return () => this.listeners.delete(listener);
  };

  getState = (): CaptureState => this.current;
  isRecording = (): boolean => this.current.status === 'recording';
  recordingSession = (): number | null => this.isRecording() ? this.session : null;

  private update(state: CaptureState): void {
    this.current = state;
    this.listeners.forEach((listener) => listener());
  }

  start(mode: CaptureReport['mode'] = 'interactive'): void {
    if (!import.meta.env.DEV || this.isRecording() || this.current.status === 'saving') return;
    this.session++;
    this.startEpoch = performance.timeOrigin + performance.now();
    this.startedAt = new Date().toISOString();
    this.mode = mode;
    this.callbacks = [];
    this.submissions = [];
    this.draws = [];
    this.callbackDropped = 0;
    this.submissionDropped = 0;
    this.drawDropped = 0;
    this.lastCallback = null;
    this.lastSubmission = null;
    this.events = [];
    this.droppedEvents = 0;
    this.gpuTimestamp = 'not observed';
    this.gpuRecorded = 0;
    this.gpuSkipped = 0;
    this.gpuUnsupported = 0;
    this.gpuFailed = 0;
    this.gpuPending = 0;
    this.lastContext = '';
    this.longTasks = typeof PerformanceObserver !== 'undefined' &&
      PerformanceObserver.supportedEntryTypes?.includes('longtask') === true;
    this.update({ status: 'recording', path: null, error: null, report: null });
    setGeometryObserver((tiling, tiles, start, durationMs) => {
      this.event('geometry-generation', { durationMs, detail: { thread: 'main', scope: 'tile generator', tiling, tiles } }, performance.timeOrigin + start);
    });
    if (this.longTasks) {
      try {
        this.observer = new PerformanceObserver((list) => {
          for (const entry of list.getEntries()) {
            this.event('long-task', { durationMs: entry.duration }, performance.timeOrigin + entry.startTime);
          }
        });
        this.observer.observe({ type: 'longtask' });
      } catch (error) {
        this.observer = null;
        this.longTasks = false;
        this.event('long-task-observer-error', { detail: { message: error instanceof Error ? error.message : String(error) } });
      }
    }
    this.timer = window.setTimeout(() => { void this.stop('timeout'); }, CAPTURE_MS);
    this.captureId = typeof crypto !== 'undefined' && typeof crypto.randomUUID === 'function' ? crypto.randomUUID() : null;
    if (this.captureId) this.checkpointTimer = window.setInterval(this.checkpoint, CHECKPOINT_MS);
    window.addEventListener('pagehide', this.onPageHide);
  }

  event(kind: string, values: { durationMs?: number; detail?: CaptureEvent['detail'] } = {}, epoch = performance.timeOrigin + performance.now()): void {
    if (!this.isRecording()) return;
    if (this.events.length >= MAX_EVENTS) {
      this.droppedEvents++;
      return;
    }
    this.events.push({ atMs: Math.max(0, epoch - this.startEpoch), kind, ...values });
  }

  context(state: TilingState, renderer: 'auto' | 'canvas' | 'webgl2' | 'webgpu', canvas: CanvasState): void {
    if (!this.isRecording()) return;
    const data = {
      tiling: state.currentTiling, zoom: state.zoomLevel, panX: state.panX, panY: state.panY,
      tileSize: state.tileSize, rotation: state.rotation, rotationCenter: state.rotationCenter,
      playing: state.playing, motion: state.motion, patternParams: state.patternParams,
      colorScheme: state.colorScheme, customPalette: state.customPalette, renderStyle: state.renderStyle,
      rendererSelection: renderer, actualRenderer: canvas.renderer, rendererDetail: canvas.rendererDetail,
      fallback: canvas.rendererFallback, width: canvas.width, height: canvas.height,
      tileCount: canvas.tileCount, tileCountAvailable: canvas.tileCountAvailable,
      visible: !document.hidden, experiments: gpuExperiments,
    };
    const serialized = JSON.stringify(data);
    if (serialized !== this.lastContext) {
      this.lastContext = serialized;
      this.event('context', { detail: { snapshot: serialized } });
    }
    if (!state.playing || document.hidden) this.resetFrameIntervals();
  }

  resetFrameIntervals(): void {
    this.lastCallback = null;
    this.lastSubmission = null;
  }

  callback(time: number): void {
    if (!this.isRecording()) return;
    if (this.lastCallback !== null) {
      const interval = time - this.lastCallback;
      if (this.callbacks.length < MAX_SAMPLES) this.callbacks.push(interval);
      else this.callbackDropped++;
      if (interval > 50) this.event('callback-gap', { durationMs: interval }, performance.timeOrigin + time);
    }
    this.lastCallback = time;
  }

  submission(time: number): void {
    if (!this.isRecording()) return;
    if (this.lastSubmission !== null) {
      const interval = time - this.lastSubmission;
      if (this.submissions.length < MAX_SAMPLES) this.submissions.push(interval);
      else this.submissionDropped++;
      if (interval > 50) this.event('submission-gap', { durationMs: interval }, performance.timeOrigin + time);
    }
    this.lastSubmission = time;
  }

  draw(durationMs: number, renderer: string, prepared: boolean, start: number): void {
    if (!this.isRecording()) return;
    if (this.draws.length < MAX_SAMPLES) this.draws.push(durationMs);
    else this.drawDropped++;
    if (durationMs > 50) this.event('slow-draw-submission', {
      durationMs, detail: { renderer, prepared },
    }, performance.timeOrigin + start);
  }

  gpuCapability(value: string): void {
    if (this.isRecording() && this.gpuTimestamp !== value) {
      this.gpuTimestamp = value;
      this.event('gpu-timestamp-capability', { detail: { status: value } });
    }
  }

  gpuBegin(): number | null {
    if (!this.isRecording()) return null;
    if (this.gpuPending >= 2) {
      this.gpuSkipped++;
      return null;
    }
    this.gpuPending++;
    return this.session;
  }

  gpuSkip(): void {
    if (this.isRecording()) this.gpuSkipped++;
  }

  gpuUnavailable(): void {
    if (this.isRecording()) this.gpuUnsupported++;
  }

  gpuFinish(
    session: number, kind: string, durationMs: number | null, error?: string,
    passes?: Record<string, number | null>, extra: Record<string, number> = {},
  ): void {
    if (session !== this.session) return;
    this.gpuPending = Math.max(0, this.gpuPending - 1);
    if (!this.isRecording()) return;
    if (durationMs !== null) this.gpuRecorded++;
    else this.gpuFailed++;
    this.event('gpu-timestamp', { durationMs: durationMs ?? undefined, detail: {
      pass: kind, error: error ?? null,
      ...Object.fromEntries(Object.entries(passes ?? {}).map(([name, value]) => [`${name}Ms`, value])),
      ...extra,
    } });
  }

  async stop(reason: Exclude<CaptureReport['stopReason'], 'checkpoint'> = 'manual'): Promise<void> {
    if (!this.isRecording()) return;
    if (this.timer !== null) window.clearTimeout(this.timer);
    this.timer = null;
    if (this.checkpointTimer !== null) window.clearInterval(this.checkpointTimer);
    this.checkpointTimer = null;
    window.removeEventListener('pagehide', this.onPageHide);
    for (const entry of this.observer?.takeRecords() ?? []) {
      this.event('long-task', { durationMs: entry.duration }, performance.timeOrigin + entry.startTime);
    }
    this.observer?.disconnect();
    this.observer = null;
    setGeometryObserver(null);
    const report = this.buildReport(reason);
    const captureId = this.captureId;
    this.captureId = null;
    this.update({ status: 'saving', path: null, error: null, report });
    if (reason === 'navigation') {
      try {
        sessionStorage.setItem(PENDING_REPORT_KEY, JSON.stringify(report));
        if (captureId) sessionStorage.setItem(PENDING_CAPTURE_KEY, captureId);
      } catch (error) {
        this.update({ status: 'error', path: null, error: `Cannot preserve the report during navigation: ${error instanceof Error ? error.message : String(error)}`, report });
      }
    } else if (this.checkpointInFlight) {
      await this.checkpointInFlight;
    }
    await this.save(report, reason === 'navigation', captureId);
  }

  // Periodic partial saves keep data from captures that end in a tab crash.
  private checkpoint = (): void => {
    if (!this.isRecording() || !this.captureId || this.checkpointInFlight) return;
    const report = this.buildReport('checkpoint');
    this.checkpointInFlight = fetch(`/__tessella_perf?capture=${this.captureId}&checkpoint=1`, {
      method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(report),
    }).then(() => undefined, () => undefined).finally(() => { this.checkpointInFlight = null; });
  };

  private buildReport(reason: CaptureReport['stopReason']): CaptureReport {
    return {
      schema: 1, kind: 'tessella-interactive-performance',
      startedAt: this.startedAt, durationMs: performance.timeOrigin + performance.now() - this.startEpoch,
      stopReason: reason, mode: this.mode,
      timingBoundary: this.mode === 'startup' ? 'Application bootstrap, before React mount' : 'Capture button activation',
      environment: {
        userAgent: navigator.userAgent, devicePixelRatio: window.devicePixelRatio,
        appVersion: import.meta.env.VITE_APP_VERSION, build: 'development',
      },
      limitations: [
        'Callback and submission intervals do not measure presented frames.',
        'CPU submission duration is not GPU completion or queue wait time.',
        'GPU timestamps measure sampled pass execution, not presentation.',
      ],
      capabilities: { longTasks: this.longTasks, gpuTimestamp: this.gpuTimestamp },
      intervals: { callbacks: summary(this.callbacks, this.callbackDropped), submissions: summary(this.submissions, this.submissionDropped) },
      drawCpu: summary(this.draws, this.drawDropped),
      events: [...this.events], droppedEvents: this.droppedEvents,
      gpuSamples: {
        recorded: this.gpuRecorded, skipped: this.gpuSkipped, unsupported: this.gpuUnsupported,
        failed: this.gpuFailed, incomplete: this.gpuPending,
      },
    };
  }

  async recoverPending(): Promise<void> {
    let saved: string | null;
    try {
      saved = sessionStorage.getItem(PENDING_REPORT_KEY);
      if (!saved) return;
      const report = JSON.parse(saved) as CaptureReport;
      if (report.schema !== 1 || report.kind !== 'tessella-interactive-performance') {
        throw new Error('The saved pending report is invalid.');
      }
      let captureId: string | null = null;
      try {
        captureId = sessionStorage.getItem(PENDING_CAPTURE_KEY);
      } catch {
        captureId = null;
      }
      this.update({ status: 'saving', path: null, error: null, report });
      await this.save(report, false, captureId);
    } catch (error) {
      this.update({ status: 'error', path: null, error: `Could not recover the pending report: ${error instanceof Error ? error.message : String(error)}`, report: null });
    }
  }

  private async save(report: CaptureReport, keepalive: boolean, captureId: string | null = null): Promise<void> {
    try {
      const response = await fetch(captureId ? `/__tessella_perf?capture=${captureId}` : '/__tessella_perf', {
        method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(report),
        keepalive,
      });
      if (!response.ok) throw new Error(`Save failed (HTTP ${response.status}): ${await response.text()}`);
      const body: { path?: string } = await response.json();
      if (!body.path) throw new Error('Save response did not include a report path.');
      if (report.stopReason === 'navigation') {
        try {
          if (sessionStorage.getItem(PENDING_REPORT_KEY) === JSON.stringify(report)) {
            sessionStorage.removeItem(PENDING_REPORT_KEY);
            sessionStorage.removeItem(PENDING_CAPTURE_KEY);
          }
        } catch {
          // A successful workspace save does not depend on session storage.
        }
      }
      this.update({ status: 'saved', path: body.path, error: null, report });
    } catch (error) {
      this.update({ status: 'error', path: null, error: error instanceof Error ? error.message : String(error), report });
    }
  }

  private onPageHide = (): void => {
    void this.stop('navigation');
  };
}

export const performanceCapture = new PerformanceCapture();

export function startStartupCapture(): void {
  if (!import.meta.env.DEV) return;
  const url = new URL(window.location.href);
  if (url.searchParams.get('perfCapture') !== 'startup') {
    void performanceCapture.recoverPending();
    return;
  }
  url.searchParams.delete('perfCapture');
  window.history.replaceState(window.history.state, '', url);
  performanceCapture.start('startup');
}
