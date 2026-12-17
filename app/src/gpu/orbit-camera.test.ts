import { expect, it } from 'vitest';
import { mat4 } from 'wgpu-matrix';
import { createOrbitCamera } from './orbit-camera';

it('returns a finite WebGPU projection-view matrix and responds to orbit and dolly', () => {
  const camera = createOrbitCamera();
  const initial = camera.viewProjection(16 / 9);
  expect(initial).toHaveLength(16);
  expect(Array.from(initial).every(Number.isFinite)).toBe(true);

  camera.orbit(0.25, 0.1);
  camera.dolly(0.5);
  expect(camera.snapshot().distance).toBe(2);
  expect(camera.viewProjection(1)).not.toEqual(initial);
});

it('clamps dolly and pitch and restores the original camera on reset', () => {
  const camera = createOrbitCamera({ yaw: 0.2, pitch: 0.1, distance: 3 });
  camera.orbit(2, 20);
  camera.dolly(0.001);
  expect(camera.snapshot().distance).toBe(0.25);
  expect(camera.snapshot().pitch).toBeLessThan(Math.PI / 2);
  camera.reset();
  expect(camera.snapshot()).toEqual({ target: [0, 0, 0], distance: 3, yaw: 0.2, pitch: 0.1 });
});

it('rejects invalid aspect ratios and dolly factors', () => {
  const camera = createOrbitCamera();
  expect(() => camera.viewProjection(0)).toThrow(/aspect/);
  expect(() => camera.dolly(Number.NaN)).toThrow(/Dolly/);
  expect(() => camera.orbit(Number.POSITIVE_INFINITY, 0)).toThrow(/deltas/);
});

it('uses the library projection convention in the frame matrix', () => {
  const camera = createOrbitCamera({ yaw: 0, pitch: 0, target: [0, 0, 0], distance: 4 });
  const view = mat4.lookAt([0, 0, 4], [0, 0, 0], [0, 1, 0]);
  const projection = mat4.perspective(Math.PI / 4, 1, 0.05, 100);
  expect(camera.viewProjection(1)).toEqual(mat4.multiply(projection, view));
});
