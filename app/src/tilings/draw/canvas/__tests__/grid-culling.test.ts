import { describe, expect, it, vi } from 'vitest';
import { INITIAL_STATE } from '@/tilings/scene/state';
import { SceneGeometry } from '@/tilings/scene/visible-geometry';
import { TilingRenderer } from '../renderer';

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

});
