import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest';
import { InteractiveGpuRuntime } from '@/lib/gpu-runtime';
import { createWebGl2Renderer, packScene } from '@/lib/gpu-renderer';
import { generateGeometry, geometryDetailSize, geometryVisibleBounds, RenderOptions } from '@/lib/tiling-algorithms';
import { bbox, boundsIntersect } from '@/lib/tilings/geometry';
import { INITIAL_STATE } from '@/lib/permalink';
import { TilingType } from '@/types/tiling';

vi.mock('@/lib/gpu-renderer', async (importOriginal) => {
  const original = await importOriginal<typeof import('@/lib/gpu-renderer')>();
  return {
    ...original,
    createWebGl2Renderer: vi.fn(() => ({
      draw: vi.fn(), updateScene: vi.fn(), destroy: vi.fn(), failure: () => null,
      subscribeFailure: () => () => {}, capture: async () => null, flush: async () => {},
    })),
  };
});

const width = 200;
const height = 150;
const surfaces = {
  webgpu: Object.assign(Object.create(null), { width, height }),
  webgl2: Object.assign(Object.create(null), { width, height }),
};
let requests: number;
let delayed: (() => void)[] | null;

beforeEach(() => {
  vi.clearAllMocks();
  requests = 0;
  delayed = null;
  vi.stubGlobal('Worker', class {
    onmessage: ((event: MessageEvent) => void) | null = null;
    terminate() {}
    postMessage({ type, options }: { type: TilingType; options: RenderOptions }) {
      requests++;
      const scene = generateGeometry(type, options, width, height, width * 0.75, height * 0.75);
      const finish = () => this.onmessage?.(new MessageEvent('message', {
        data: { packed: packScene(scene, options), tileCount: scene.length, timings: null },
      }));
      if (delayed) delayed.push(finish);
      else queueMicrotask(finish);
    }
  });
});

afterEach(() => vi.unstubAllGlobals());

describe('GPU scene reuse', () => {
  it.each(['square', 'truncated-square', 'penrose', 'ammann-beenker'] as const)(
    'reuses %s geometry for zoom changes within coverage and detail',
    async (type) => {
      const runtime = new InteractiveGpuRuntime('webgl2');
      const options = { ...INITIAL_STATE, zoomLevel: 0.5 };
      await runtime.render(type, options, width, height, 1, surfaces);
      for (const zoomLevel of [0.6, 0.45, 0.25, 0.5]) {
        const next = { ...options, zoomLevel };
        expect(runtime.isReady(type, next, width, height, 1)).toBe(true);
        expect((await runtime.render(type, next, width, height, 1, surfaces)).prepared).toBe(false);
      }
      expect(requests).toBe(1);
      expect(createWebGl2Renderer).toHaveBeenCalledOnce();
    },
  );

  it('rebuilds in the worker when zoom or pan exceeds actual coverage', async () => {
    const runtime = new InteractiveGpuRuntime('webgl2');
    const options = { ...INITIAL_STATE, zoomLevel: 0.5 };
    await runtime.render('square', options, width, height, 1, surfaces);
    for (const next of [{ ...options, zoomLevel: 0.1 }, { ...options, panX: 5000 }]) {
      expect(runtime.isReady('square', next, width, height, 1)).toBe(false);
      await runtime.render('square', next, width, height, 1, surfaces);
    }
    expect(requests).toBe(3);
    expect(createWebGl2Renderer).toHaveBeenCalledOnce();
    expect(vi.mocked(createWebGl2Renderer).mock.results[0].value.updateScene).toHaveBeenCalledTimes(2);
  });

  it('keeps useful in-flight geometry instead of cancelling it for a nearby view', async () => {
    delayed = [];
    const runtime = new InteractiveGpuRuntime('webgl2');
    const options = { ...INITIAL_STATE, zoomLevel: 0.5 };
    const first = runtime.warm('square', options, width, height, 1, surfaces);
    const next = { ...options, zoomLevel: 0.6 };
    const second = runtime.warm('square', next, width, height, 1, surfaces);
    expect(requests).toBe(1);
    delayed[0]();
    expect(await first).toBe('ready');
    expect(await second).toBe('ready');
    expect(runtime.isReady('square', next, width, height, 1)).toBe(true);
  });

  it('holds the complete frame instead of drawing an uncovered view while a worker is delayed', async () => {
    const runtime = new InteractiveGpuRuntime('webgl2');
    const options = { ...INITIAL_STATE, zoomLevel: 0.5 };
    await runtime.render('square', options, width, height, 1, surfaces);
    const renderer = vi.mocked(createWebGl2Renderer).mock.results[0].value;
    delayed = [];
    const next = runtime.render('square', { ...options, panX: 5000 }, width, height, 1, surfaces);
    expect(renderer.draw).toHaveBeenCalledOnce();
    delayed[0]();
    await next;
    expect(renderer.draw).toHaveBeenCalledTimes(2);
  });

  it('never installs an obsolete worker result for a distant replacement view', async () => {
    delayed = [];
    const runtime = new InteractiveGpuRuntime('webgl2');
    const options = { ...INITIAL_STATE, zoomLevel: 0.5 };
    const first = runtime.warm('square', options, width, height, 1, surfaces);
    const next = { ...options, panX: 5000 };
    const second = runtime.warm('square', next, width, height, 1, surfaces);
    expect(requests).toBe(2);
    delayed[1]();
    delayed[0]();
    expect(await first).toBe('stale');
    expect(await second).toBe('ready');
    expect(runtime.isReady('square', next, width, height, 1)).toBe(true);
    expect(runtime.isReady('square', options, width, height, 1)).toBe(false);
  });

  it('does not reuse P1 geometry when its covering seed changes', async () => {
    const runtime = new InteractiveGpuRuntime('webgl2');
    const options = { ...INITIAL_STATE, zoomLevel: 0.5,
      patternParams: { penroseType: 'P1' as const, iterations: 4 } };
    await runtime.render('penrose', options, width, height, 1, surfaces);
    expect(runtime.isReady('penrose', { ...options, zoomLevel: 0.6 }, width, height, 1)).toBe(true);
    expect(runtime.isReady('penrose', { ...options, zoomLevel: 0.25 }, width, height, 1)).toBe(false);
  });

  it('reuses adaptive detail within a level and rebuilds at the next level', async () => {
    const runtime = new InteractiveGpuRuntime('webgl2');
    const options = { ...INITIAL_STATE, zoomLevel: 0.2,
      patternParams: { penroseType: 'P3' as const, iterations: 7 } };
    const near = { ...options, zoomLevel: 0.202 };
    expect(geometryDetailSize('penrose', near, width, height))
      .toBe(geometryDetailSize('penrose', options, width, height));
    await runtime.render('penrose', options, width, height, 1, surfaces);
    await runtime.render('penrose', near, width, height, 1, surfaces);
    expect(requests).toBe(1);
    const changed = { ...options, zoomLevel: 0.3 };
    expect(geometryDetailSize('penrose', changed, width, height))
      .not.toBe(geometryDetailSize('penrose', options, width, height));
    await runtime.render('penrose', changed, width, height, 1, surfaces);
    expect(requests).toBe(2);
  });

  it.each(['P1', 'P2', 'P3'] as const)('selects %s detail independently of renderer padding', (variant) => {
    const options = { ...INITIAL_STATE, zoomLevel: 0.2,
      patternParams: { penroseType: variant, iterations: variant === 'P1' ? 4 : 7 } };
    const view = geometryVisibleBounds('penrose', options, width, height);
    const keys = (padding: number) => generateGeometry(
      'penrose', options, width, height, width * padding, height * padding,
    ).filter(({ tile }) => boundsIntersect(bbox(tile.vertices), view))
      .map(({ tile }) => tile.vertices.map(({ x, y }) => `${Math.round(x * 1e4)},${Math.round(y * 1e4)}`).sort().join(';'))
      .sort();
    const plain = keys(0);
    expect(plain.length).toBeGreaterThan(0);
    expect(keys(0.75)).toEqual(plain);
  });
});
