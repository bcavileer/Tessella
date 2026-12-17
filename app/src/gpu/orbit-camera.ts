import { mat4 } from 'wgpu-matrix';

export interface OrbitCameraOptions {
  target?: readonly [number, number, number];
  distance?: number;
  yaw?: number;
  pitch?: number;
  fieldOfView?: number;
  near?: number;
  far?: number;
  minDistance?: number;
  maxDistance?: number;
}

const DEFAULTS = {
  distance: 4,
  yaw: 0.65,
  pitch: 0.35,
  fieldOfView: Math.PI / 4,
  near: 0.05,
  far: 100,
  minDistance: 0.25,
  maxDistance: 40,
} as const;

export function createOrbitCamera(options: OrbitCameraOptions = {}) {
  const initial = {
    target: options.target ?? [0, 0, 0] as const,
    distance: options.distance ?? DEFAULTS.distance,
    yaw: options.yaw ?? DEFAULTS.yaw,
    pitch: options.pitch ?? DEFAULTS.pitch,
  };
  const minDistance = options.minDistance ?? DEFAULTS.minDistance;
  const maxDistance = options.maxDistance ?? DEFAULTS.maxDistance;
  const fieldOfView = options.fieldOfView ?? DEFAULTS.fieldOfView;
  const near = options.near ?? DEFAULTS.near;
  const far = options.far ?? DEFAULTS.far;
  const parameters = [
    ...initial.target, initial.distance, initial.yaw, initial.pitch, fieldOfView,
    near, far, minDistance, maxDistance,
  ];
  const clampDistance = (value: number) => Math.max(minDistance, Math.min(maxDistance, value));
  const clampPitch = (value: number) =>
    Math.max(-Math.PI / 2 + 0.01, Math.min(Math.PI / 2 - 0.01, value));
  let target = [...initial.target] as [number, number, number];
  let distance = clampDistance(initial.distance);
  let yaw = initial.yaw;
  let pitch = clampPitch(initial.pitch);

  if (!(minDistance > 0) || !(maxDistance >= minDistance) || !(near > 0) || !(far > near)) {
    throw new RangeError('Invalid orbit camera distance or clipping range.');
  }
  if (!parameters.every(Number.isFinite) || !(fieldOfView > 0 && fieldOfView < Math.PI)) {
    throw new RangeError('Orbit camera parameters must be finite and the field of view must be between 0 and pi.');
  }

  return {
    orbit(deltaYaw: number, deltaPitch: number): void {
      if (!Number.isFinite(deltaYaw) || !Number.isFinite(deltaPitch)) {
        throw new RangeError('Orbit deltas must be finite.');
      }
      yaw += deltaYaw;
      pitch = clampPitch(pitch + deltaPitch);
    },
    dolly(scale: number): void {
      if (!(scale > 0) || !Number.isFinite(scale)) throw new RangeError('Dolly scale must be finite and positive.');
      distance = clampDistance(distance * scale);
    },
    setTarget(next: readonly [number, number, number]): void {
      if (!next.every(Number.isFinite)) throw new RangeError('Orbit target must be finite.');
      target = [...next];
    },
    reset(): void {
      target = [...initial.target];
      distance = clampDistance(initial.distance);
      yaw = initial.yaw;
      pitch = clampPitch(initial.pitch);
    },
    viewProjection(aspect: number): Float32Array {
      if (!(aspect > 0) || !Number.isFinite(aspect)) throw new RangeError('Camera aspect must be finite and positive.');
      const cosPitch = Math.cos(pitch);
      const eye: [number, number, number] = [
        target[0] + distance * cosPitch * Math.sin(yaw),
        target[1] + distance * Math.sin(pitch),
        target[2] + distance * cosPitch * Math.cos(yaw),
      ];
      const view = mat4.lookAt(eye, target, [0, 1, 0]);
      const projection = mat4.perspective(fieldOfView, aspect, near, far);
      return mat4.multiply(projection, view);
    },
    snapshot() {
      return { target: [...target] as [number, number, number], distance, yaw, pitch };
    },
  };
}
