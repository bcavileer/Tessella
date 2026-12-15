import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest';
import { performanceCapture } from '@/lib/performance-capture';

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

  it('ignores inactive events and summarizes intervals and GPU sample outcomes', async () => {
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

});
