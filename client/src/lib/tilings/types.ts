import { PatternParameters, Tile, TilingType } from '@/types/tiling';
import { Bounds } from './geometry';

/**
 * A tile generator is a pure function: given the world-space bounds that must
 * be covered, the base tile size, and pattern parameters, it returns the tiles.
 * No canvas, no DOM — generators are directly unit-testable.
 */
export type TileGenerator = (
  bounds: Bounds,
  tileSize: number,
  params: PatternParameters,
  detailBounds?: Bounds
) => Promise<Tile[]>;

/** Declarative description of one pattern-specific control. */
export type ParamControl = (
  | {
      kind: 'select';
      key: keyof PatternParameters;
      label: string;
      options: { value: string; label: string }[];
      defaultValue: string;
    }
  | {
      kind: 'slider';
      key: keyof PatternParameters;
      label: string;
      min: number;
      max: number;
      step: number;
      defaultValue: number;
      format: (value: number) => string;
    }
) & { visibleWhen?: (params: PatternParameters) => boolean };

export interface TilingEntry {
  id: TilingType;
  name: string;
  notation: string;
  category: 'Regular' | 'Semi-Regular' | 'Non-Periodic';
  periodic: boolean;
  symmetryGroup: string | ((params: PatternParameters) => string);
  description: string;
  /** Pattern-specific controls rendered by the sidebar. */
  controls: ParamControl[];
  generate: TileGenerator;
}
