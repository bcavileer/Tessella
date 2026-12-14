import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest';
import { performanceCapture } from '@/lib/performance-capture';
import { INITIAL_STATE } from '@/lib/permalink';
import { sampleGpuRender } from '@/lib/gpu/gpu-timing';

describe('interactive performance capture', () => {
  beforeEach(() => {
    vi.useFakeTimers();
    const target = new EventTarget();
    vi.stubGlobal('window', Object.assign(target, {
      setTimeout, clearTimeout, setInterval, clearInterval, devicePixelRatio: 2,
    }));
    vi.stubGlobal('document', { hidden: false });
    vi.stubGlobal('navigator', { userAgent: 'test browser' });
    vi.stubGlobal('PerformanceObserver', undefined);
    const storage = new Map<string, string>();
    vi.stubGlobal('sessionStorage', {
      getItem: (key: string) => storage.get(key) ?? null,
      setItem: (key: string, value: string) => storage.set(key, value),
      removeItem: (key: string) => storage.delete(key),
    });
    vi.stubGlobal('fetch', vi.fn(async () => ({
      ok: true, json: async () => ({ path: 'tmp/performance-reports/test.json' }),
    })));
  });

  afterEach(async () => {
    if (performanceCapture.isRecording()) await performanceCapture.stop();
    vi.useRealTimers();
    vi.unstubAllGlobals();
  });

  it('does nothing when disabled and summarizes active intervals and GPU results', async () => {
    performanceCapture.event('ignored');
    performanceCapture.start();
    performanceCapture.callback(0);
    performanceCapture.callback(10);
    performanceCapture.callback(60);
    performanceCapture.callback(160);
    performanceCapture.resetFrameIntervals();
    performanceCapture.callback(10000);
    performanceCapture.callback(10020);
    performanceCapture.submission(0);
    performanceCapture.submission(40);
    performanceCapture.draw(12, 'canvas', false, 1);
    const gpu = performanceCapture.gpuBegin();
    expect(gpu).not.toBeNull();
    performanceCapture.gpuFinish(gpu!, 'render', 2);
    performanceCapture.gpuFinish(performanceCapture.gpuBegin()!, 'render', null, 'failed');
    performanceCapture.gpuBegin();
    await performanceCapture.stop();
    const report = performanceCapture.getState().report!;
    expect(report.intervals.callbacks).toMatchObject({
      count: 4, p50Ms: 20, p95Ms: 100, p99Ms: 100, maxMs: 100,
      overMs: { '33.34': 2, '50': 1, '100': 0, '250': 0 },
    });
    expect(report.intervals.submissions.p50Ms).toBe(40);
    expect(report.drawCpu.p50Ms).toBe(12);
    expect(report.gpuSamples).toEqual({ recorded: 1, failed: 1, skipped: 0, unsupported: 0, incomplete: 1 });
    expect(report.events.some((event) => event.kind === 'ignored')).toBe(false);
    expect(performanceCapture.getState().status).toBe('saved');
  });

  it('bounds samples and records changes and comparable worker timestamps', async () => {
    performanceCapture.start();
    const started = performance.timeOrigin + performance.now();
    for (let i = 0; i <= 16388; i++) performanceCapture.callback(i * 16);
    performanceCapture.event('worker-transfer', { durationMs: 3 }, started + 10);
    const canvas = {
      width: 800, height: 600, context: null, tileCount: 0, renderTime: 0, fps: 0,
      renderer: 'canvas' as const, rendererDetail: null, rendererFallback: null, tileCountAvailable: true,
    };
    performanceCapture.context(INITIAL_STATE, 'auto', canvas);
    performanceCapture.context(INITIAL_STATE, 'auto', canvas);
    await performanceCapture.stop();
    const report = performanceCapture.getState().report!;
    expect(report.intervals.callbacks).toMatchObject({ count: 16384, truncated: 4 });
    expect(report.events.filter((event) => event.kind === 'context')).toHaveLength(1);
    expect(report.events.find((event) => event.kind === 'worker-transfer')!.atMs).toBeCloseTo(10, 0);
  });

  it('automatically stops at the limit and preserves the report on save failure', async () => {
    vi.mocked(fetch).mockImplementation(async (url) => {
      if (String(url).includes('checkpoint=1')) throw new Error('checkpoint offline');
      throw new Error('offline');
    });
    performanceCapture.start();
    await vi.advanceTimersByTimeAsync(60_000);
    expect(performanceCapture.getState()).toMatchObject({
      status: 'error', error: 'offline', report: { stopReason: 'timeout' },
    });
  });

  it('saves periodic checkpoints that the final report replaces', async () => {
    performanceCapture.start();
    performanceCapture.event('before-checkpoint');
    await vi.advanceTimersByTimeAsync(20_000);
    expect(performanceCapture.getState().status).toBe('recording');
    const calls = vi.mocked(fetch).mock.calls;
    expect(calls).toHaveLength(2);
    const [checkpointUrl, checkpointInit] = calls[0] as [string, RequestInit];
    const capture = /capture=([0-9a-f-]{36})&checkpoint=1$/.exec(checkpointUrl)?.[1];
    expect(capture).toBeDefined();
    const checkpoint = JSON.parse(String(checkpointInit.body));
    expect(checkpoint.stopReason).toBe('checkpoint');
    expect(checkpoint.events.some((event: { kind: string }) => event.kind === 'before-checkpoint')).toBe(true);
    await performanceCapture.stop();
    expect(calls.at(-1)?.[0]).toBe(`/__tessella_perf?capture=${capture}`);
    await vi.advanceTimersByTimeAsync(20_000);
    expect(calls).toHaveLength(3);
  });

  it('recovers a navigation report if the keepalive save fails', async () => {
    vi.mocked(fetch).mockRejectedValueOnce(new Error('keepalive unavailable'));
    performanceCapture.start();
    await performanceCapture.stop('navigation');
    expect(performanceCapture.getState().status).toBe('error');
    await performanceCapture.recoverPending();
    expect(performanceCapture.getState()).toMatchObject({
      status: 'saved', report: { stopReason: 'navigation' },
    });
    expect(sessionStorage.getItem('tessella.performance.pending')).toBeNull();
    const [firstUrl] = vi.mocked(fetch).mock.calls[0] as [string];
    expect(vi.mocked(fetch).mock.calls.at(-1)?.[0]).toBe(firstUrl);
    expect(firstUrl).toMatch(/\?capture=[0-9a-f-]{36}$/);
  });

  it('records unsupported and asynchronously read GPU timestamps', async () => {
    vi.stubGlobal('GPUBufferUsage', { QUERY_RESOLVE: 1, COPY_SRC: 2, COPY_DST: 4, MAP_READ: 8 });
    vi.stubGlobal('GPUMapMode', { READ: 1 });
    performanceCapture.start();
    const unsupported = { features: new Set() } as GPUDevice;
    expect(sampleGpuRender(unsupported, 'render')).toBeNull();
    vi.advanceTimersByTime(1000);
    const querySet = { destroy: vi.fn() };
    const values = new BigUint64Array([1_000_000n, 3_000_000n]);
    const buffer = {
      destroy: vi.fn(), mapAsync: vi.fn(async () => {}), getMappedRange: () => values.buffer, unmap: vi.fn(),
    };
    const device = {
      features: new Set(['timestamp-query']), createQuerySet: () => querySet, createBuffer: () => buffer,
    } as GPUDevice;
    const sample = sampleGpuRender(device, 'render')!;
    const encoder = { resolveQuerySet: vi.fn(), copyBufferToBuffer: vi.fn() } as unknown as GPUCommandEncoder;
    sample.resolve(encoder);
    sample.read();
    await vi.waitFor(() => expect(querySet.destroy).toHaveBeenCalled());
    await performanceCapture.stop();
    expect(performanceCapture.getState().report).toMatchObject({
      capabilities: { gpuTimestamp: 'supported' }, gpuSamples: { recorded: 1, unsupported: 1, failed: 0, incomplete: 0 },
    });
    expect(performanceCapture.getState().report!.events).toContainEqual(
      expect.objectContaining({ kind: 'gpu-timestamp', durationMs: 2 }),
    );
  });

  it('reports each timed pass and the span across them', async () => {
    vi.stubGlobal('GPUBufferUsage', { QUERY_RESOLVE: 1, COPY_SRC: 2, COPY_DST: 4, MAP_READ: 8 });
    vi.stubGlobal('GPUMapMode', { READ: 1 });
    performanceCapture.start();
    vi.advanceTimersByTime(1000);
    const querySet = { destroy: vi.fn() };
    const values = new BigUint64Array([1_000_000n, 3_000_000n, 3_500_000n, 6_000_000n]);
    const buffer = {
      destroy: vi.fn(), mapAsync: vi.fn(async () => {}), getMappedRange: () => values.buffer, unmap: vi.fn(),
    };
    const device = {
      features: new Set(['timestamp-query']), createQuerySet: vi.fn(() => querySet), createBuffer: vi.fn(() => buffer),
    } as unknown as GPUDevice;
    const sample = sampleGpuRender(device, 'render', ['fill', 'lines'])!;
    expect(device.createQuerySet).toHaveBeenCalledWith({ type: 'timestamp', count: 4 });
    expect(sample.passWrites(1)).toEqual({ querySet, beginningOfPassWriteIndex: 2, endOfPassWriteIndex: 3 });
    const encoder = { resolveQuerySet: vi.fn(), copyBufferToBuffer: vi.fn() } as unknown as GPUCommandEncoder;
    sample.resolve(encoder);
    expect(encoder.resolveQuerySet).toHaveBeenCalledWith(querySet, 0, 4, buffer, 0);
    sample.read();
    await vi.waitFor(() => expect(querySet.destroy).toHaveBeenCalled());
    await performanceCapture.stop();
    expect(performanceCapture.getState().report!.events).toContainEqual(expect.objectContaining({
      kind: 'gpu-timestamp', durationMs: 5, detail: { pass: 'render', error: null, fillMs: 2, linesMs: 2.5 },
    }));
  });
});
