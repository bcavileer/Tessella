import { TilingType } from '@/types/tiling';
import { TilingEntry } from './types';
import { squareTiling } from './square';
import { triangularTiling } from './triangular';
import { hexagonalTiling } from './hexagonal';
import { truncatedSquareTiling } from './truncated-square';
import { trihexagonalTiling } from './trihexagonal';
import { elongatedTriangularTiling } from './elongated-triangular';
import { snubHexagonalTiling } from './snub-hexagonal';
import { truncatedHexagonalTiling } from './truncated-hexagonal';
import { snubSquareTiling } from './snub-square';
import { rhombitrihexagonalTiling } from './rhombitrihexagonal';
import { penroseTiling } from './penrose';
import { ammannBeenkerTiling } from './ammann-beenker';

export type { TilingEntry, ParamControl, TileGenerator } from './types';
export type { Bounds } from './geometry';

/** All available tilings, in sidebar display order. */
export const TILING_REGISTRY: TilingEntry[] = [
  squareTiling,
  triangularTiling,
  hexagonalTiling,
  truncatedSquareTiling,
  trihexagonalTiling,
  elongatedTriangularTiling,
  snubHexagonalTiling,
  truncatedHexagonalTiling,
  snubSquareTiling,
  rhombitrihexagonalTiling,
  penroseTiling,
  ammannBeenkerTiling,
];

const byId = new Map<TilingType, TilingEntry>(
  TILING_REGISTRY.map((t) => [t.id, t])
);

export function getTiling(id: TilingType): TilingEntry {
  const entry = byId.get(id);
  if (!entry) throw new Error(`Unknown tiling: ${id}`);
  return entry;
}
