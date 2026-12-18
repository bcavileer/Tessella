// Typed view of the exact figure data emitted by `lake -d proofs exe emit_number_line`
// from Tessella.Exact.NumberLine. Import only from instrument modules, so the
// data loads with the lazily loaded figure and never with chapter metadata.
import raw from './number-line-data.json';

export interface Fraction {
  numerator: number;
  denominator: number;
}

export type GridPoint = readonly [number, number];
export type GridTriangle = readonly [GridPoint, GridPoint, GridPoint];

export interface Approximation {
  p: number;
  q: number;
  square: number;
  diagonalSquare: number;
  difference: number;
}

export interface ParityReading {
  count: number;
  even: boolean;
  square: number;
  twiceSquare: number;
}

const fraction = ([numerator, denominator]: readonly number[]): Fraction => ({ numerator, denominator });
const triangle = (vertices: readonly (readonly number[])[]): GridTriangle =>
  vertices.map(([x, y]) => [x, y] as const) as unknown as GridTriangle;

export const COMMON_STEP = {
  positions: raw.commonStep.positions.map(fraction),
  /** `landings[position][pieces - 1]` is [whole steps short of or on the point, lands exactly]. */
  landings: raw.commonStep.landings as unknown as readonly (readonly (readonly [number, boolean])[])[],
};

export const MIDPOINT = {
  endpoints: raw.midpoint.endpoints.map(fraction),
  midpoints: raw.midpoint.midpoints.map((row) => row.map(fraction)),
};

export const DIAGONAL = {
  initial: raw.diagonal.initial.map(triangle),
  final: raw.diagonal.final.map(triangle),
  square: raw.diagonal.square.map(([x, y]) => [x, y] as const),
};

export const APPROXIMATIONS: readonly Approximation[] = raw.approximations.map(
  ([p, q, square, diagonalSquare, difference]) => ({ p, q, square, diagonalSquare, difference }),
);

export const PARITY: readonly ParityReading[] = raw.parity.counts.map((count, index) => ({
  count,
  ...raw.parity.readings[index],
}));

export function fractionLabel({ numerator, denominator }: Fraction): string {
  return denominator === 1 ? String(numerator) : `${numerator}/${denominator}`;
}

export function fractionValue({ numerator, denominator }: Fraction): number {
  return numerator / denominator;
}
