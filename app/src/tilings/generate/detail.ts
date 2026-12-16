export const PENROSE_TILE_BUDGET = 30_000;
export const AMMANN_MAX_LINES = 160;

// Closer levels reduce abrupt changes while keeping detail independent of zoom history.
export function adaptiveTileSize(base: number, minimum: number): number {
  if (minimum <= base) return base;
  const level = Math.ceil(Math.log(minimum / base) / Math.log(1.25));
  return base * 1.25 ** level;
}
