export type MatchPrecision = 'exact' | 'approximate';

export interface SnapResult<T> {
  value: T;
  snapped: boolean;
  exact: boolean;
  distance: number;
}

export interface SnapPoint {
  x: number;
  y: number;
}

export interface SnapTarget extends SnapPoint {
  id: string;
}

export function snapScalar(value: number, interval: number, capture: number): SnapResult<number> {
  if (!Number.isFinite(value) || !Number.isFinite(interval) || interval <= 0 ||
      !Number.isFinite(capture) || capture < 0) {
    throw new RangeError('Snap values must be finite, with a positive interval and non-negative capture.');
  }
  const target = Math.round(value / interval) * interval;
  const distance = Math.abs(value - target);
  const snapped = distance <= capture;
  return { value: snapped ? target : value, snapped, exact: distance === 0, distance };
}

export function snapAngle(
  angle: number,
  step: number,
  capture: number,
  period = 360,
): SnapResult<number> {
  if (!Number.isFinite(angle) || !Number.isFinite(step) || step <= 0 ||
      !Number.isFinite(period) || period <= 0 || !Number.isFinite(capture) || capture < 0) {
    throw new RangeError('Angle snap values must be finite, with positive step and period and non-negative capture.');
  }
  const normalized = ((angle % period) + period) % period;
  const target = (Math.round(normalized / step) * step) % period;
  const directDistance = Math.abs(normalized - target);
  const distance = Math.min(directDistance, period - directDistance);
  const snapped = distance <= capture;
  return {
    value: snapped ? target : normalized,
    snapped,
    exact: distance === 0,
    distance,
  };
}

export function snapPoint(
  point: SnapPoint,
  targets: readonly SnapTarget[],
  capture: number,
): SnapResult<SnapPoint> & { target?: SnapTarget } {
  if (!Number.isFinite(point.x) || !Number.isFinite(point.y) ||
      !Number.isFinite(capture) || capture < 0) {
    throw new RangeError('Point and capture values must be finite, with non-negative capture.');
  }
  let nearest: SnapTarget | undefined;
  let distance = Number.POSITIVE_INFINITY;
  for (const target of targets) {
    if (!Number.isFinite(target.x) || !Number.isFinite(target.y)) {
      throw new RangeError(`Snap target "${target.id}" must have finite coordinates.`);
    }
    const nextDistance = Math.hypot(point.x - target.x, point.y - target.y);
    if (nextDistance < distance) {
      nearest = target;
      distance = nextDistance;
    }
  }
  const snappedTarget = nearest !== undefined && distance <= capture ? nearest : undefined;
  const snapped = snappedTarget !== undefined;
  return {
    value: snappedTarget ? { x: snappedTarget.x, y: snappedTarget.y } : point,
    target: snappedTarget,
    snapped,
    exact: snapped && distance === 0,
    distance,
  };
}
