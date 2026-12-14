import { describe, expect, it, vi } from 'vitest';
import { INITIAL_STATE } from '@/lib/permalink';
import { SceneGeometry, TilingRenderer } from '@/lib/tilings/tiling-algorithms';

function tile(x: number): SceneGeometry {
  const vertices = [{ x, y: 40 }, { x: x + 1, y: 41 }, { x, y: 42 }];
  return { tile: { vertices, center: { x: 0, y: 0 } }, vertices };
}

function context() {
  return {
    canvas: { width: 200, height: 200 },
    miterLimit: 10,
    lineWidth: 1,
    strokeStyle: '',
    fillStyle: '',
    save: vi.fn(), restore: vi.fn(), translate: vi.fn(), rotate: vi.fn(), scale: vi.fn(),
    getTransform: vi.fn(() => ({ a: 2, b: 0, c: 0, d: 2, e: 0, f: 0 })),
    beginPath: vi.fn(), moveTo: vi.fn(), lineTo: vi.fn(), closePath: vi.fn(),
    stroke: vi.fn(), fill: vi.fn(), fillRect: vi.fn(),
  };
}

const options = {
  ...INITIAL_STATE,
  zoomLevel: 1,
  renderStyle: { ...INITIAL_STATE.renderStyle, gridVisible: true, gridWidth: 2 },
};

describe('GPU composite grid culling', () => {
  it('skips off-screen groups while retaining edge miters and stroke order on reuse', async () => {
    const scene = [
      ...Array.from({ length: 32 }, () => tile(1000)),
      ...Array.from({ length: 32 }, () => tile(-8)),
      ...Array.from({ length: 32 }, (_, i) => tile(10 + i)),
    ];
    const ctx = context();
    const renderer = new TilingRenderer(ctx as CanvasRenderingContext2D, 100, 100);
    await renderer.renderGeometryAsync(scene, options, () => true, true);
    expect(ctx.stroke).toHaveBeenCalledTimes(64);
    expect(ctx.moveTo.mock.calls.map(([x]) => x)).toEqual([
      ...Array(32).fill(-8), ...Array.from({ length: 32 }, (_, i) => 10 + i),
    ]);

    ctx.stroke.mockClear();
    ctx.moveTo.mockClear();
    ctx.getTransform.mockReturnValue({ a: 2, b: 0, c: 0, d: 2, e: -2000, f: 0 });
    await renderer.renderGeometryAsync(scene, options, () => true, true);
    expect(ctx.stroke).toHaveBeenCalledTimes(32);
    expect(ctx.moveTo.mock.calls.every(([x]) => x === 1000)).toBe(true);
  });

  it('does not cache incomplete bounds after cancellation', async () => {
    const scene = [
      ...Array.from({ length: 128 }, () => tile(1000)),
      ...Array.from({ length: 128 }, () => tile(20)),
    ];
    const ctx = context();
    const renderer = new TilingRenderer(ctx as CanvasRenderingContext2D, 100, 100);
    const current = vi.fn().mockReturnValueOnce(true).mockReturnValue(false);
    expect(await renderer.renderGeometryAsync(scene, options, current, true)).toBeNull();
    expect(ctx.restore).toHaveBeenCalled();
    await renderer.renderGeometryAsync(scene, options, () => true, true);
    expect(ctx.stroke).toHaveBeenCalledTimes(128);
  });

  it('leaves the Canvas fill-and-grid path unculled', async () => {
    const scene = Array.from({ length: 32 }, () => tile(1000));
    const ctx = context();
    const renderer = new TilingRenderer(ctx as CanvasRenderingContext2D, 100, 100);
    await renderer.renderGeometryAsync(scene, options, () => true);
    expect(ctx.fill).toHaveBeenCalledTimes(32);
    expect(ctx.stroke).toHaveBeenCalledTimes(32);
    expect(ctx.getTransform).not.toHaveBeenCalled();
  });
});
