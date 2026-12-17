import { describe, expect, it } from 'vitest';
import { applyRotation4D, createFourDCameraController, rotate4D } from './rotation-4d';

const vertexDirection = {
  id: 'vertex',
  label: 'Vertex direction',
  direction: [1, 0, 0, 0] as const,
};

function determinant4(matrix: Float64Array): number {
  const rows = [0, 1, 2, 3].map((row) =>
    [0, 1, 2, 3].map((column) => matrix[column * 4 + row]));
  const minor = (values: number[][], row: number, column: number) =>
    values.filter((_, index) => index !== row).map((current) =>
      current.filter((_, index) => index !== column));
  const determinant3 = (values: number[][]) =>
    values[0][0] * (values[1][1] * values[2][2] - values[1][2] * values[2][1]) -
    values[0][1] * (values[1][0] * values[2][2] - values[1][2] * values[2][0]) +
    values[0][2] * (values[1][0] * values[2][1] - values[1][1] * values[2][0]);
  return rows[0].reduce((sum, value, column) =>
    sum + (column % 2 === 0 ? 1 : -1) * value * determinant3(minor(rows, 0, column)), 0);
}

describe('4D camera rotations', () => {
  it('composes plane rotations as proper orthogonal matrices', () => {
    const matrix = rotate4D(rotate4D(new Float64Array([
      1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1,
    ]), 'xw', 0.7), 'yz', -0.3);
    const columns = [0, 1, 2, 3].map((column) =>
      [0, 1, 2, 3].map((row) => matrix[column * 4 + row]));
    for (let left = 0; left < 4; left++) {
      for (let right = 0; right < 4; right++) {
        const dot = columns[left].reduce((sum, value, index) => sum + value * columns[right][index], 0);
        expect(dot).toBeCloseTo(left === right ? 1 : 0, 12);
      }
    }
    expect(determinant4(matrix)).toBeCloseTo(1, 12);
  });

  it('maps selected snap directions exactly and magnetically snaps a nearby drag', () => {
    const camera = createFourDCameraController([vertexDirection]);
    camera.selectSnap('vertex');
    applyRotation4D(camera.snapshot().rotation, [0, 0, 0, 1])
      .forEach((value, index) => expect(value).toBeCloseTo(vertexDirection.direction[index], 12));
    camera.drag(8, 0);
    expect(camera.snapshot().snappedDirection).toBe('vertex');
    applyRotation4D(camera.snapshot().rotation, [0, 0, 0, 1])
      .forEach((value, index) => expect(value).toBeCloseTo(vertexDirection.direction[index], 12));
  });

  it('supports all rotation planes from keyboard, fine nudges, reset, and invalid input guards', () => {
    const camera = createFourDCameraController([]);
    const initial = camera.snapshot().rotation;
    expect(camera.handleKey('ArrowLeft')).toBe(true);
    expect(camera.handleKey('e', true)).toBe(true);
    expect(camera.handleKey('r')).toBe(true);
    expect(camera.snapshot().rotation).not.toEqual(initial);
    expect(camera.handleKey(' ')).toBe(false);
    expect(() => camera.nudge('zw', 1)).not.toThrow();
    expect(camera.handleKey('Escape')).toBe(true);
    expect(camera.snapshot().rotation).toEqual(initial);
    expect(() => camera.drag(Number.NaN, 0)).toThrow(/Drag deltas/);
    expect(() => createFourDCameraController([{
      ...vertexDirection,
      direction: [0, 0, 0, 0],
    }])).toThrow(/nonzero/);
  });
});
