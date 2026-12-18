export interface RationalTarget {
  kind: 'rational';
  id: string;
  label: string;
  numerator: number;
  denominator: number;
  value: number;
}

export interface IrrationalTarget {
  kind: 'irrational';
  id: string;
  label: string;
  value: number;
}

export interface ApproximatePosition {
  kind: 'approximate';
  value: number;
}

export type NumberLineTarget = RationalTarget | IrrationalTarget;
export type NumberLinePosition = NumberLineTarget | ApproximatePosition;

const MAX_DENOMINATOR = 16;

/** A fraction exactly as supplied: the pair is kept as given, never reduced or re-signed. */
export function rationalTarget(numerator: number, denominator: number): RationalTarget {
  if (!Number.isSafeInteger(numerator) || !Number.isSafeInteger(denominator) || denominator < 1) {
    throw new RangeError('Rational coordinates must be safe integers with a positive denominator.');
  }
  return {
    kind: 'rational',
    id: `q:${numerator}/${denominator}`,
    label: denominator === 1 ? String(numerator) : `${numerator}/${denominator}`,
    numerator,
    denominator,
    value: numerator / denominator,
  };
}

/** The largest tick denominator a stage draws at this zoom. */
export function denominatorForScale(pixelsPerUnit: number): number {
  if (!Number.isFinite(pixelsPerUnit) || pixelsPerUnit <= 0) {
    throw new RangeError('Scale must be a positive finite number.');
  }
  return Math.max(1, Math.min(MAX_DENOMINATOR, Math.floor(pixelsPerUnit / 80)));
}

export function snapNumberLinePosition(
  value: number,
  targets: readonly NumberLineTarget[],
  pixelsPerUnit: number,
  capturePixels: number,
): { position: NumberLinePosition; distancePixels: number } {
  if (!Number.isFinite(value) || !Number.isFinite(pixelsPerUnit) || pixelsPerUnit <= 0 ||
      !Number.isFinite(capturePixels) || capturePixels < 0) {
    throw new RangeError('Position and capture values must be finite, with a positive scale and non-negative capture.');
  }

  let nearest: NumberLineTarget | undefined;
  let distancePixels = Number.POSITIVE_INFINITY;
  for (const target of targets) {
    if (!Number.isFinite(target.value)) {
      throw new RangeError(`Number-line target "${target.id}" must have a finite position.`);
    }
    const distance = Math.abs(value - target.value) * pixelsPerUnit;
    if (distance < distancePixels) {
      nearest = target;
      distancePixels = distance;
    }
  }

  return nearest && distancePixels <= capturePixels
    ? { position: nearest, distancePixels }
    : { position: { kind: 'approximate', value }, distancePixels };
}

export function formatNumberLinePosition(position: NumberLinePosition): string {
  if (position.kind === 'rational') return position.label;
  const rounded = Math.abs(position.value) < 0.00005 ? 0 : position.value;
  const decimal = rounded.toFixed(4).replace(/\.?0+$/, '');
  return position.kind === 'irrational'
    ? `${position.label} ≈ ${decimal}`
    : `≈${decimal}`;
}
