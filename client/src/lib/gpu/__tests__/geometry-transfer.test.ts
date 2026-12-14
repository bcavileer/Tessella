import { describe, expect, it } from 'vitest';
import { decodeGeometry, encodeGeometry } from '@/lib/gpu/geometry-transfer';
import { SceneGeometry } from '@/lib/tilings/tiling-algorithms';

describe('geometry transfer', () => {
  it('preserves triangles, quadrilaterals, fill vertices and metadata', () => {
    const scene: SceneGeometry[] = [
      {
        tile: {
          vertices: [{ x: 1e9, y: 1 }, { x: 1e9 + 2, y: 1 }, { x: 1e9, y: 3 }],
          center: { x: 1e9 + 2 / 3, y: 5 / 3 },
          color: '#123456',
        },
        vertices: [{ x: 1e9 + 0.1, y: 1.1 }, { x: 1e9 + 1.8, y: 1.1 }, { x: 1e9 + 0.1, y: 2.8 }],
      },
      {
        tile: {
          vertices: [{ x: 0, y: 0 }, { x: 2, y: 0 }, { x: 2, y: 2 }, { x: 0, y: 2 }],
          center: { x: 1, y: 1 },
          colorIndex: 0,
        },
        vertices: [{ x: 0, y: 0 }, { x: 2, y: 0 }, { x: 2, y: 2 }, { x: 0, y: 2 }],
      },
    ];
    expect(decodeGeometry(encodeGeometry(scene))).toEqual(scene);
  });

  it('rejects truncated or non-finite transferred coordinates', () => {
    expect(() => decodeGeometry({ values: new Float64Array([3, 0, 0, NaN]), colors: [null] })).toThrow();
    expect(() => decodeGeometry({
      values: new Float64Array([3, 0, 0, NaN, Infinity, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
      colors: [null],
    })).toThrow();
  });
});
