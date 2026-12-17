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

function gcd(a: number, b: number): number {
  let left = Math.abs(a);
  let right = Math.abs(b);
  while (right !== 0) [left, right] = [right, left % right];
  return left;
}

export function rationalTarget(numerator: number, denominator: number): RationalTarget {
  if (!Number.isSafeInteger(numerator) || !Number.isSafeInteger(denominator) || denominator === 0) {
    throw new RangeError('Rational coordinates must be safe integers with a non-zero denominator.');
  }
  const sign = denominator < 0 ? -1 : 1;
  const divisor = gcd(numerator, denominator);
  const reducedNumerator = sign * numerator / divisor;
  const reducedDenominator = Math.abs(denominator) / divisor;
  const label = reducedDenominator === 1
    ? String(reducedNumerator)
    : `${reducedNumerator}/${reducedDenominator}`;
  return {
    kind: 'rational',
    id: `q:${reducedNumerator}/${reducedDenominator}`,
    label,
    numerator: reducedNumerator,
    denominator: reducedDenominator,
    value: reducedNumerator / reducedDenominator,
  };
}

export function rationalTicks(
  min: number,
  max: number,
  maxDenominator: number,
): RationalTarget[] {
  if (!Number.isFinite(min) || !Number.isFinite(max) || min > max ||
      !Number.isInteger(maxDenominator) || maxDenominator < 1 || maxDenominator > MAX_DENOMINATOR) {
    throw new RangeError('Number-line bounds must be finite and ordered; denominator must be from 1 to 16.');
  }

  const unique = new Map<string, RationalTarget>();
  for (let denominator = 1; denominator <= maxDenominator; denominator++) {
    const first = Math.ceil(min * denominator - Number.EPSILON * 8);
    const last = Math.floor(max * denominator + Number.EPSILON * 8);
    for (let numerator = first; numerator <= last; numerator++) {
      const target = rationalTarget(numerator, denominator);
      unique.set(target.id, target);
    }
  }
  return Array.from(unique.values()).sort((left, right) => left.value - right.value);
}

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
