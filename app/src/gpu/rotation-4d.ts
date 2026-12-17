export type Rotation4Plane = 'xy' | 'xz' | 'xw' | 'yz' | 'yw' | 'zw';
export type Rotation4 = Float64Array;

export interface SnapDirection4 {
  id: string;
  label: string;
  direction: readonly [number, number, number, number];
}

export interface FourDCameraOptions {
  sensitivity?: number;
  snapThreshold?: number;
  nudgeStep?: number;
  fineNudgeStep?: number;
}

export interface FourDCameraSnapshot {
  rotation: Rotation4;
  snappedDirection: string | null;
}

const AXIS: Record<Rotation4Plane, readonly [number, number]> = {
  xy: [0, 1],
  xz: [0, 2],
  xw: [0, 3],
  yz: [1, 2],
  yw: [1, 3],
  zw: [2, 3],
};
const KEY_NUDGES: Record<string, readonly [Rotation4Plane, -1 | 1]> = {
  ArrowLeft: ['xw', 1],
  ArrowRight: ['xw', -1],
  ArrowUp: ['yw', 1],
  ArrowDown: ['yw', -1],
  q: ['xy', -1],
  e: ['xy', 1],
  a: ['xz', -1],
  d: ['xz', 1],
  z: ['yz', -1],
  c: ['yz', 1],
  r: ['zw', 1],
  f: ['zw', -1],
};
const DEFAULT_SENSITIVITY = 0.006;
const DEFAULT_SNAP_THRESHOLD = 0.055;
const DEFAULT_NUDGE_STEP = Math.PI / 180;
const DEFAULT_FINE_NUDGE_STEP = Math.PI / 1800;
const EPSILON = 1e-12;

function normalizedDirection(
  direction: readonly [number, number, number, number],
  name: string,
): [number, number, number, number] {
  if (!direction.every(Number.isFinite)) throw new RangeError(`${name} must be finite.`);
  const length = Math.hypot(...direction);
  if (!(length > 0)) throw new RangeError(`${name} must be nonzero.`);
  return direction.map((value) => value / length) as [number, number, number, number];
}

function dot4(
  left: readonly number[],
  right: readonly number[],
): number {
  return left[0] * right[0] + left[1] * right[1] + left[2] * right[2] + left[3] * right[3];
}

function rotatePlane(rotation: Rotation4, plane: Rotation4Plane, angle: number): Rotation4 {
  if (!Number.isFinite(angle)) throw new RangeError('Rotation angle must be finite.');
  const [first, second] = AXIS[plane];
  const cosine = Math.cos(angle);
  const sine = Math.sin(angle);
  const result = rotation.slice();
  for (let column = 0; column < 4; column++) {
    const firstValue = rotation[column * 4 + first];
    const secondValue = rotation[column * 4 + second];
    result[column * 4 + first] = cosine * firstValue - sine * secondValue;
    result[column * 4 + second] = sine * firstValue + cosine * secondValue;
  }
  return result;
}

export function rotate4D(
  rotation: Rotation4,
  plane: Rotation4Plane,
  angle: number,
): Rotation4 {
  if (rotation.length !== 16 || !Array.from(rotation).every(Number.isFinite)) {
    throw new RangeError('A 4D rotation must contain 16 finite matrix values.');
  }
  return rotatePlane(rotation, plane, angle);
}

export function applyRotation4D(
  rotation: Rotation4,
  vector: readonly [number, number, number, number],
): [number, number, number, number] {
  if (rotation.length !== 16 || !Array.from(rotation).every(Number.isFinite) ||
      !vector.every(Number.isFinite)) {
    throw new RangeError('Rotation and vector values must be finite.');
  }
  return [0, 1, 2, 3].map((row) =>
    rotation[row] * vector[0] +
    rotation[4 + row] * vector[1] +
    rotation[8 + row] * vector[2] +
    rotation[12 + row] * vector[3],
  ) as [number, number, number, number];
}

function alignNormalTo(
  rotation: Rotation4,
  target: readonly [number, number, number, number],
): Rotation4 {
  const normal = applyRotation4D(rotation, [0, 0, 0, 1]);
  const cosine = Math.max(-1, Math.min(1, dot4(normal, target)));
  if (cosine > 1 - EPSILON) return rotation.slice();

  let tangent = target.map((value, index) => value - cosine * normal[index]);
  let sine = Math.hypot(...tangent);
  if (sine <= EPSILON) {
    const basis = [0, 1, 2, 3]
      .map((index) => [index, Math.abs(normal[index])] as const)
      .sort((left, right) => left[1] - right[1])[0][0];
    tangent = [0, 0, 0, 0];
    tangent[basis] = 1;
    const projection = dot4(tangent, normal);
    tangent = tangent.map((value, index) => value - projection * normal[index]);
    sine = Math.hypot(...tangent);
  }
  tangent = tangent.map((value) => value / sine);
  const angle = Math.atan2(sine, cosine);
  const cosineDelta = Math.cos(angle) - 1;
  const sineDelta = Math.sin(angle);
  const result = new Float64Array(16);
  for (let column = 0; column < 4; column++) {
    const vector = [0, 1, 2, 3].map((row) => rotation[column * 4 + row]);
    const alongNormal = dot4(normal, vector);
    const alongTangent = dot4(tangent, vector);
    for (let row = 0; row < 4; row++) {
      result[column * 4 + row] = vector[row] +
        cosineDelta * (normal[row] * alongNormal + tangent[row] * alongTangent) +
        sineDelta * (tangent[row] * alongNormal - normal[row] * alongTangent);
    }
  }
  return result;
}

export function createFourDCameraController(
  snapDirections: readonly SnapDirection4[],
  options: FourDCameraOptions = {},
) {
  const sensitivity = options.sensitivity ?? DEFAULT_SENSITIVITY;
  const snapThreshold = options.snapThreshold ?? DEFAULT_SNAP_THRESHOLD;
  const nudgeStep = options.nudgeStep ?? DEFAULT_NUDGE_STEP;
  const fineNudgeStep = options.fineNudgeStep ?? DEFAULT_FINE_NUDGE_STEP;
  if (![sensitivity, snapThreshold, nudgeStep, fineNudgeStep].every(Number.isFinite) ||
      !(sensitivity > 0) || snapThreshold < 0 || snapThreshold > Math.PI ||
      !(nudgeStep > 0) || !(fineNudgeStep > 0)) {
    throw new RangeError('4D camera sensitivity, snap threshold, and nudge steps are invalid.');
  }
  const ids = new Set<string>();
  const targets = snapDirections.map((target) => {
    if (!target.id || !target.label || ids.has(target.id)) {
      throw new RangeError('4D snap directions need unique, nonempty ids and labels.');
    }
    ids.add(target.id);
    return { ...target, direction: normalizedDirection(target.direction, `Snap direction ${target.id}`) };
  });
  const identity = new Float64Array([
    1, 0, 0, 0,
    0, 1, 0, 0,
    0, 0, 1, 0,
    0, 0, 0, 1,
  ]);
  let rotation = identity.slice();
  let snappedDirection: string | null = null;

  function snapIfNear(): void {
    const normal = applyRotation4D(rotation, [0, 0, 0, 1]);
    let nearest: (typeof targets)[number] | undefined;
    let nearestAngle = Infinity;
    for (const target of targets) {
      const angle = Math.acos(Math.max(-1, Math.min(1, dot4(normal, target.direction))));
      if (angle < nearestAngle) {
        nearest = target;
        nearestAngle = angle;
      }
    }
    if (nearest && nearestAngle <= snapThreshold) {
      rotation = alignNormalTo(rotation, nearest.direction);
      snappedDirection = nearest.id;
    } else {
      snappedDirection = null;
    }
  }

  function nudge(plane: Rotation4Plane, amount: number): void {
    rotation = rotatePlane(rotation, plane, amount);
    snapIfNear();
  }

  function reset(): void {
    rotation = identity.slice();
    snappedDirection = null;
  }

  return {
    drag(deltaX: number, deltaY: number): void {
      if (!Number.isFinite(deltaX) || !Number.isFinite(deltaY)) {
        throw new RangeError('Drag deltas must be finite.');
      }
      rotation = rotatePlane(rotation, 'xw', deltaX * sensitivity);
      rotation = rotatePlane(rotation, 'yw', -deltaY * sensitivity);
      snapIfNear();
    },
    nudge(plane: Rotation4Plane, direction: -1 | 1, fine = false): void {
      nudge(plane, direction * (fine ? fineNudgeStep : nudgeStep));
    },
    selectSnap(id: string): void {
      const target = targets.find((candidate) => candidate.id === id);
      if (!target) throw new RangeError(`Unknown 4D snap direction: ${id}`);
      rotation = alignNormalTo(rotation, target.direction);
      snappedDirection = target.id;
    },
    handleKey(key: string, fine = false): boolean {
      if (key === 'Escape') {
        reset();
        return true;
      }
      const mapping = KEY_NUDGES[key];
      if (!mapping) return false;
      nudge(mapping[0], mapping[1] * (fine ? fineNudgeStep : nudgeStep));
      return true;
    },
    reset(): void {
      reset();
    },
    snapshot(): FourDCameraSnapshot {
      return { rotation: rotation.slice(), snappedDirection };
    },
    snapDirections: targets.map(({ id, label, direction }) => ({ id, label, direction: [...direction] })),
  };
}
