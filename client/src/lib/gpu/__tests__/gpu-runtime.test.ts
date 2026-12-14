import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest';
import { InteractiveGpuRuntime } from '@/lib/gpu/gpu-runtime';
import { createWebGl2Renderer } from '@/lib/gpu/webgl-renderer';
import { packScene } from '@/lib/gpu/gpu-packing';
import { generateGeometryAsync, geometryDetailSize, geometryFrameBounds, geometryVisibleBounds, RenderOptions, withAdaptivePeriodicPadding } from '@/lib/tilings/tiling-algorithms';
import { NativeGeneratorLimitError } from '@/lib/native/lean-native';
import { bbox, boundsIntersect } from '@/lib/tilings/geometry';
import { INITIAL_STATE } from '@/lib/permalink';
import { TilingType } from '@/types/tiling';
import { encodeGeometry } from '@/lib/gpu/geometry-transfer';

vi.mock('@/lib/gpu/webgl-renderer', async (importOriginal) => {
  const original = await importOriginal<typeof import('@/lib/gpu/webgl-renderer')>();
  return {
    ...original,
    createWebGl2Renderer: vi.fn(() => ({
      draw: vi.fn(), updateScene: vi.fn(), destroy: vi.fn(), failure: () => null,
      subscribeFailure: () => () => {}, capture: async () => new Uint8ClampedArray(width * height * 4), flush: async () => {},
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
let created: number;
let terminated: number;
let malformed: boolean;
let failWorker: boolean;
let workerPadding: number | null;

beforeEach(() => {
  vi.clearAllMocks();
  requests = 0;
  delayed = null;
  created = 0;
  terminated = 0;
  malformed = false;
  failWorker = false;
  workerPadding = null;
  vi.stubGlobal('Worker', class {
    onmessage: ((event: MessageEvent) => void) | null = null;
    onerror: ((event: ErrorEvent) => void) | null = null;
    constructor() { created++; }
    terminate() { terminated++; }
    postMessage({ type, options, includeScene, padX, padY }: {
      type: TilingType; options: RenderOptions; includeScene?: boolean; padX: number; padY: number;
    }) {
      requests++;
      if (failWorker) {
        queueMicrotask(() => this.onerror?.({ message: 'forced worker failure' } as ErrorEvent));
        return;
      }
      const finish = () => {
        if (workerPadding !== null) padX = padY = workerPadding;
        void generateGeometryAsync(type, options, width, height, padX, padY).then((scene) =>
          this.onmessage?.(new MessageEvent('message', {
            data: { packed: packScene(scene, options), tileCount: scene.length, timings: null, padX, padY,
              geometry: includeScene ? (malformed
                ? { values: new Float64Array([3, 0, 0, NaN]), colors: [null] }
                : encodeGeometry(scene)) : null },
          })),
        );
      };
      if (delayed) delayed.push(finish);
      else queueMicrotask(finish);
    }
  });
});

afterEach(() => vi.unstubAllGlobals());

describe('GPU scene reuse', () => {
  it('retries an oversized periodic margin with only the required edge padding', async () => {
    const generate = vi.fn()
      .mockRejectedValueOnce(new NativeGeneratorLimitError('limit'))
      .mockResolvedValueOnce('scene');
    const result = await withAdaptivePeriodicPadding('hexagonal', INITIAL_STATE, 150, 100, generate);
    expect(result).toEqual({ value: 'scene', padX: 4.75, padY: 4.75 });
    expect(generate.mock.calls).toEqual([[150, 100], [4.75, 4.75]]);
  });

  it('propagates a real visible-area refusal and unrelated errors', async () => {
    const limit = new NativeGeneratorLimitError('visible area exceeds limit');
    const generate = vi.fn().mockRejectedValue(limit);
    await expect(withAdaptivePeriodicPadding('hexagonal', INITIAL_STATE, 150, 100, generate))
      .rejects.toBe(limit);
    expect(generate).toHaveBeenCalledTimes(2);
    const other = new Error('unrelated failure');
    const fail = vi.fn().mockRejectedValue(other);
    await expect(withAdaptivePeriodicPadding('hexagonal', INITIAL_STATE, 150, 100, fail))
      .rejects.toBe(other);
    expect(fail).toHaveBeenCalledOnce();
  });

  it.each(['square', 'truncated-square', 'ammann-beenker'] as const)(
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

  it('does not reuse worker geometry beyond its reduced padding', async () => {
    workerPadding = 5;
    const runtime = new InteractiveGpuRuntime('webgl2');
    await runtime.render('hexagonal', INITIAL_STATE, width, height, 1, surfaces);
    const moved = { ...INITIAL_STATE, panX: 20 };
    expect(runtime.isReady('hexagonal', moved, width, height, 1)).toBe(false);
    await runtime.render('hexagonal', moved, width, height, 1, surfaces);
    expect(requests).toBe(2);
  });

  it('rebuilds an in-flight nearby view if the worker reduces its coverage', async () => {
    workerPadding = 5;
    delayed = [];
    const runtime = new InteractiveGpuRuntime('webgl2');
    const first = runtime.render('hexagonal', INITIAL_STATE, width, height, 1, surfaces);
    const moved = runtime.render('hexagonal', { ...INITIAL_STATE, panX: 20 }, width, height, 1, surfaces);
    expect(requests).toBe(1);
    delayed[0]();
    await first;
    expect(requests).toBe(2);
    delayed[1]();
    expect((await moved).kind).toBe('webgl2');
    expect(runtime.isReady('hexagonal', { ...INITIAL_STATE, panX: 20 }, width, height, 1)).toBe(true);
  });

  it('packs flat geometry on the main thread when the geometry worker fails', async () => {
    failWorker = true;
    const runtime = new InteractiveGpuRuntime('webgl2');
    const result = await runtime.render('square', INITIAL_STATE, width, height, 1, surfaces);
    expect(result.kind).toBe('webgl2');
    expect(result.tileCount).toBeGreaterThan(0);
    expect(result.diagnostics).toContain('GPU geometry preparation failed: forced worker failure');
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

  it('reuses an idle Worker for a new P3 view and terminates it on disposal', async () => {
    const runtime = new InteractiveGpuRuntime('webgl2');
    const options = { ...INITIAL_STATE, patternParams: { penroseType: 'P3' as const, iterations: 4 } };
    await runtime.render('penrose', options, width, height, 1, surfaces);
    await runtime.render('penrose', { ...options, panX: 5000 }, width, height, 1, surfaces);
    expect(created).toBe(1);
    expect(requests).toBe(2);
    runtime.destroy();
    expect(terminated).toBe(1);
  });

  it('rejects malformed P3 transfer without replacing the active scene and recovers', async () => {
    const runtime = new InteractiveGpuRuntime('webgl2');
    const options = { ...INITIAL_STATE, patternParams: { penroseType: 'P3' as const, iterations: 4 } };
    await runtime.render('penrose', options, width, height, 1, surfaces);
    const renderer = vi.mocked(createWebGl2Renderer).mock.results[0].value;
    malformed = true;
    await expect(runtime.render('penrose', { ...options, panX: 5000 }, width, height, 1, surfaces))
      .rejects.toThrow('Invalid geometry');
    expect(renderer.updateScene).not.toHaveBeenCalled();
    expect(renderer.destroy).not.toHaveBeenCalled();
    malformed = false;
    await runtime.render('penrose', { ...options, panX: 5000 }, width, height, 1, surfaces);
    expect(createWebGl2Renderer).toHaveBeenCalledTimes(2);
    expect(renderer.destroy).toHaveBeenCalledOnce();
    runtime.destroy();
  });

  it('does not reuse P1 geometry when its covering seed changes', async () => {
    const runtime = new InteractiveGpuRuntime('webgl2');
    const options = { ...INITIAL_STATE, zoomLevel: 0.5,
      patternParams: { penroseType: 'P1' as const, iterations: 4 } };
    await runtime.render('penrose', options, width, height, 1, surfaces);
    expect(runtime.isReady('penrose', { ...options, zoomLevel: 0.6 }, width, height, 1)).toBe(true);
    expect(runtime.isReady('penrose', { ...options, zoomLevel: 0.25 }, width, height, 1)).toBe(false);
  });

  it('keeps P3 detail fixed across zoom changes within coverage', async () => {
    const runtime = new InteractiveGpuRuntime('webgl2');
    const options = { ...INITIAL_STATE, zoomLevel: 0.25,
      patternParams: { penroseType: 'P3' as const, iterations: 4 } };
    const near = { ...options, zoomLevel: 0.251 };
    expect(geometryDetailSize('penrose', near, width, height))
      .toBe(geometryDetailSize('penrose', options, width, height));
    await runtime.render('penrose', options, width, height, 1, surfaces);
    await runtime.render('penrose', near, width, height, 1, surfaces);
    expect(requests).toBe(1);
    const changed = { ...options, zoomLevel: 0.3 };
    expect(geometryDetailSize('penrose', changed, width, height))
      .toBe(geometryDetailSize('penrose', options, width, height));
    await runtime.render('penrose', changed, width, height, 1, surfaces);
    expect(requests).toBe(1);
  });

  it.each([
    ['P2', 0], ['P2', 200], ['P3', 0], ['P3', 200],
  ] as const)(
    'reuses covered %s geometry while rotating with pan %i',
    async (variant, panX) => {
      const runtime = new InteractiveGpuRuntime('webgl2');
      const options = {
        ...INITIAL_STATE,
        zoomLevel: 0.5,
        panX,
        patternParams: { penroseType: variant, iterations: 4 },
        motion: { ...INITIAL_STATE.motion, rotate: true, rotationPhase: 0 },
      };
      await runtime.render('penrose', options, width, height, 1, surfaces);
      const pad = options.renderStyle.gridWidth + 4;
      const initialScene = await generateGeometryAsync('penrose', options, width, height, pad, pad);
      const visibleKeys = (scene: typeof initialScene, next: RenderOptions) => {
        const bounds = geometryFrameBounds(next, width, height, pad, pad);
        return scene.filter(({ tile }) => boundsIntersect(bbox(tile.vertices), bounds))
          .map(({ tile }) => tile.vertices.map(({ x, y }) => `${Math.round(x * 1e4)},${Math.round(y * 1e4)}`).sort().join(';'))
          .sort();
      };
      for (const rotationPhase of [0.005, 0.01, 0.02]) {
        const next = { ...options, motion: { ...options.motion, rotationPhase } };
        expect(runtime.isReady('penrose', next, width, height, 1)).toBe(true);
        expect((await runtime.render('penrose', next, width, height, 1, surfaces)).prepared).toBe(false);
        expect(visibleKeys(initialScene, next)).toEqual(
          visibleKeys(await generateGeometryAsync('penrose', next, width, height, pad, pad), next),
        );
      }
      expect(requests).toBe(1);
      await runtime.render('penrose', { ...options, panX: 5000 }, width, height, 1, surfaces);
      expect(requests).toBe(2);
      await runtime.render('penrose', { ...options, tileSize: 50 }, width, height, 1, surfaces);
      expect(requests).toBe(3);
      runtime.destroy();
    },
  );

  it.each(['P1', 'P2', 'P3'] as const)('selects %s detail independently of renderer padding', async (variant) => {
    const options = { ...INITIAL_STATE, zoomLevel: 0.2,
      patternParams: { penroseType: variant, iterations: 4 } };
    const view = geometryVisibleBounds('penrose', options, width, height);
    const keys = async (padding: number) => (await generateGeometryAsync(
      'penrose', options, width, height, width * padding, height * padding,
    )).filter(({ tile }) => boundsIntersect(bbox(tile.vertices), view))
      .map(({ tile }) => tile.vertices.map(({ x, y }) => `${Math.round(x * 1e4)},${Math.round(y * 1e4)}`).sort().join(';'))
      .sort();
    const plain = await keys(0);
    expect(plain.length).toBeGreaterThan(0);
    expect(await keys(0.75)).toEqual(plain);
  });
});
