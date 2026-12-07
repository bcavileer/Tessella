import { describe, expect, it } from 'vitest';
import { frameStatistics, pixelDifference } from '@/lib/gpu-benchmark';
import { gpuUniforms, packScene, triangulatePolygon } from '@/lib/gpu-renderer';
import { polygonArea } from '@/lib/tilings/geometry';
import { INITIAL_STATE } from '@/lib/permalink';

describe('GPU benchmark statistics', () => {
  it('computes stable percentiles and FPS from whole frames', () => {
    expect(frameStatistics([1, 2, 3, 4], [10, 20, 30, 40])).toEqual({
      samples: 4,
      jsMsP50: 2,
      jsMsP95: 4,
      frameMsP50: 20,
      frameMsP95: 40,
      frameMsP99: 40,
      fps: 40,
    });
  });

  it('handles an empty failed run without invalid numbers', () => {
    expect(frameStatistics([], [])).toMatchObject({ samples: 0, fps: 0, frameMsP95: 0 });
  });

  it('triangulates concave polygons without changing their area', () => {
    const polygon = [
      { x: 0, y: 0 },
      { x: 4, y: 0 },
      { x: 4, y: 4 },
      { x: 2, y: 1.5 },
      { x: 0, y: 4 },
    ];
    const triangles = triangulatePolygon(polygon);
    const area = triangles.reduce((sum, triangle) => sum + polygonArea(triangle), 0);
    expect(triangles).toHaveLength(3);
    expect(area).toBeCloseTo(polygonArea(polygon), 8);
  });

  it('separates minor color rounding from meaningful pixel differences', () => {
    const reference = new Uint8ClampedArray([10, 20, 30, 255, 100, 100, 100, 255]);
    const pixels = new Uint8ClampedArray([11, 22, 31, 255, 110, 100, 100, 255]);
    expect(pixelDifference(reference, pixels)).toEqual({
      exactMismatch: 1,
      meanAbsoluteError: 1.75,
      mismatchTolerance4: 0.5,
    });
  });

  it('packs configurable screen-width grid quads', () => {
    const scene = [{
      tile: {
        center: { x: 0, y: 0 },
        vertices: [
          { x: -10, y: -10 },
          { x: 10, y: -10 },
          { x: 10, y: 10 },
          { x: -10, y: 10 },
        ],
      },
      vertices: [
        { x: -10, y: -10 },
        { x: 10, y: -10 },
        { x: 10, y: 10 },
        { x: -10, y: 10 },
      ],
    }];
    const packed = packScene(scene, {
      ...INITIAL_STATE,
      zoomLevel: 2,
      renderStyle: { ...INITIAL_STATE.renderStyle, gridWidth: 2, gridVisible: true },
    });
    expect(packed.lineVertexCount).toBe(24);
    expect(packed.vertices).toHaveLength((6 + 24) * 9);
    expect(gpuUniforms(
      { ...INITIAL_STATE, renderStyle: { ...INITIAL_STATE.renderStyle, gridWidth: 3.5 } },
      100,
      100,
    )[14]).toBe(3.5);
  });
});
