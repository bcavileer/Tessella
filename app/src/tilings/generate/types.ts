import type { Bounds, Tile } from './polygon';

export type TilingType = 
  | 'square' 
  | 'triangular' 
  | 'hexagonal' 
  | 'truncated-square' 
  | 'trihexagonal' 
  | 'elongated-triangular'
  | 'snub-hexagonal'
  | 'truncated-hexagonal' 
  | 'snub-square' 
  | 'rhombitrihexagonal'
  | 'truncated-trihexagonal'
  | 'penrose' 
  | 'ammann-beenker';

export interface PatternParameters {
  // Truncated Square specific: 0–1, fraction of the maximum corner cut.
  // 1.0 produces the regular 4.8.8 tiling; 0 degenerates to the square tiling.
  truncationLevel?: number;
  
  // Triangular specific
  triangleType?: 'equilateral' | 'isosceles' | 'scalene';
  
  // Hexagonal specific
  hexOrientation?: 'pointy' | 'flat';
  
  // Penrose specific
  penroseType?: 'P1' | 'P2' | 'P3';
  iterations?: number; // Number of substitution iterations
  
  // Snub Square specific: mirror image selection
  snubChirality?: 'left' | 'right';

  // Ammann–Beenker window shifts are integer numerators over 10,000.
  ammannConstruction?: 'cut-and-project' | 'multigrid';
  phasonX?: number;
  phasonY?: number;
}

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
