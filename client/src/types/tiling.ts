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

export type ColorScheme = 'default' | 'rainbow' | 'monochrome' | 'pastel' | 'ocean' | 'sunset' | 'forest' | 'neon' | 'earth' | 'gradient' | 'custom';

export interface CustomPalette {
  version: 1;
  colors: string[];
  style: 'swatches' | 'gradient';
  mapping: 'shape' | 'tile' | 'spatial';
  angle: number;
  scale: number;
}

export interface MotionSettings {
  version: 2;
  rotate: boolean;
  colors: 'off' | 'sync' | 'staggered';
  linked: boolean;
  rotationSpeed: number;
  colorSpeed: number;
  rotationPhase: number;
  colorPhase: number;
}

export interface LegacyMotionSettings {
  version: 1;
  rotate: boolean;
  colors: 'off' | 'sync' | 'staggered';
  speed: number;
  phase: number;
}

export type AnimationPhases = Pick<MotionSettings, 'rotationPhase' | 'colorPhase'>;

export type AnimationSpeed = 'slow' | 'normal' | 'fast' | 'instant';
export type RotationCenter = 'pattern' | 'view';

export interface RenderStyle {
  groutColor: string;
  groutWidth: number;
  gridVisible: boolean;
  gridColor: string;
  gridWidth: number;
}

// Tiling metadata (name, notation, category, description, controls) lives in
// the tiling registry: client/src/lib/tilings/index.ts

export interface TilingState {
  currentTiling: TilingType;
  zoomLevel: number;
  panX: number;
  panY: number;
  colorScheme: ColorScheme;
  customPalette: CustomPalette;
  motion: MotionSettings;
  playing: boolean;
  animationSpeed: AnimationSpeed;
  tileSize: number;
  rotation: number;
  rotationCenter: RotationCenter;
  renderStyle: RenderStyle;
  // Pattern-specific parameters
  patternParams: PatternParameters;
}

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

export interface CanvasState {
  width: number;
  height: number;
  context: CanvasRenderingContext2D | null;
  tileCount: number;
  renderTime: number;
  buildTime?: number;
  geometryBuildTime?: number;
  frameTime?: number;
  fps: number;
  renderer: 'webgpu' | 'webgl2' | 'canvas';
  rendererFallback: string | null;
  rendererDetail: string | null;
  tileCountAvailable: boolean;
}

export interface Point {
  x: number;
  y: number;
}

export interface Tile {
  vertices: Point[];
  center: Point;
  color?: string;
  /**
   * Optional shape-class index set by generators (e.g. thick vs thin Penrose
   * rhombi). Used by color schemes to give each shape class a stable color.
   */
  colorIndex?: number;
}
