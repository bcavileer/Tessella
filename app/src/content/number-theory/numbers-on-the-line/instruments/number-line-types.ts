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

export function fractionLabel({ numerator, denominator }: Fraction): string {
  return denominator === 1 ? String(numerator) : `${numerator}/${denominator}`;
}

export function fractionValue({ numerator, denominator }: Fraction): number {
  return numerator / denominator;
}
