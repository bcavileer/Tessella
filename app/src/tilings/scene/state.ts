import type { PatternParameters, TilingType } from '@/tilings/generate/types';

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

export interface RenderOptions {
  zoomLevel: number;
  panX: number;
  panY: number;
  colorScheme: ColorScheme;
  customPalette?: CustomPalette;
  motion?: MotionSettings;
  renderStyle: RenderStyle;
  tileSize: number;
  rotation: number;
  rotationCenter: RotationCenter;
  patternParams?: PatternParameters;
}

export const MIN_ANIMATION_SPEED = 0.0001;
export const MAX_ANIMATION_SPEED = 3;
export const ANIMATION_CYCLE_SECONDS = 12;

export const DEFAULT_PALETTE: CustomPalette = {
  version: 1,
  colors: ['#ff6b35', '#ffd23f', '#00a8cc', '#8000ff'],
  style: 'swatches',
  mapping: 'tile',
  angle: 0,
  scale: 8,
};

export const DEFAULT_MOTION: MotionSettings = {
  version: 2,
  rotate: false,
  colors: 'off',
  linked: false,
  rotationSpeed: 1,
  colorSpeed: 1,
  rotationPhase: 0,
  colorPhase: 0,
};

export const INITIAL_STATE: TilingState = {
  currentTiling: 'hexagonal',
  zoomLevel: 1,
  panX: 0,
  panY: 0,
  colorScheme: 'default',
  customPalette: DEFAULT_PALETTE,
  motion: DEFAULT_MOTION,
  playing: false,
  renderStyle: {
    groutColor: '#f9fafb',
    groutWidth: 0,
    gridVisible: true,
    gridColor: '#6b7280',
    gridWidth: 0.75,
  },
  animationSpeed: 'normal',
  tileSize: 40,
  rotation: 0,
  rotationCenter: 'pattern',
  patternParams: {
    truncationLevel: 1,
    triangleType: 'equilateral',
    hexOrientation: 'pointy',
    penroseType: 'P3',
    iterations: 4,
    snubChirality: 'right',
    ammannConstruction: 'cut-and-project',
    phasonX: 0,
    phasonY: 0,
  },
};

export const COLOR_SCHEMES: ColorScheme[] = ['default', 'rainbow', 'monochrome', 'pastel', 'ocean', 'sunset', 'forest', 'neon', 'earth', 'gradient'];

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === 'object' && value !== null && !Array.isArray(value);
}

function hasKeys(value: Record<string, unknown>, keys: string[]): boolean {
  return Object.keys(value).length === keys.length && keys.every((key) => Object.hasOwn(value, key));
}

export function isCustomPalette(value: unknown): value is CustomPalette {
  return isRecord(value) && hasKeys(value, ['version', 'colors', 'style', 'mapping', 'angle', 'scale']) && value.version === 1 &&
    Array.isArray(value.colors) && value.colors.length >= 2 && value.colors.length <= 8 &&
    value.colors.every((color: unknown) => typeof color === 'string' && /^#[0-9a-f]{6}$/i.test(color)) &&
    (value.style === 'swatches' || value.style === 'gradient') &&
    (value.mapping === 'shape' || value.mapping === 'tile' || value.mapping === 'spatial') &&
    typeof value.angle === 'number' && Number.isFinite(value.angle) && value.angle >= 0 && value.angle <= 360 &&
    typeof value.scale === 'number' && Number.isFinite(value.scale) && value.scale >= 1 && value.scale <= 100;
}

function isSpeed(value: unknown): value is number {
  return typeof value === 'number' && Number.isFinite(value) &&
    value >= MIN_ANIMATION_SPEED && value <= MAX_ANIMATION_SPEED;
}

function isPhase(value: unknown): value is number {
  return typeof value === 'number' && Number.isFinite(value) && value >= 0 && value <= 1;
}

export function isMotionSettings(value: unknown): value is MotionSettings | LegacyMotionSettings {
  if (!isRecord(value) || typeof value.rotate !== 'boolean' ||
      (value.colors !== 'off' && value.colors !== 'sync' && value.colors !== 'staggered')) return false;
  if (value.version === 1) {
    return hasKeys(value, ['version', 'rotate', 'colors', 'speed', 'phase']) &&
      isSpeed(value.speed) && isPhase(value.phase);
  }
  return value.version === 2 &&
    hasKeys(value, ['version', 'rotate', 'colors', 'linked', 'rotationSpeed', 'colorSpeed', 'rotationPhase', 'colorPhase']) &&
    typeof value.linked === 'boolean' && isSpeed(value.rotationSpeed) && isSpeed(value.colorSpeed) &&
    isPhase(value.rotationPhase) && isPhase(value.colorPhase) &&
    (!value.linked || (value.rotationSpeed === value.colorSpeed && value.rotationPhase === value.colorPhase));
}

export function normalizeMotionSettings(motion: MotionSettings | LegacyMotionSettings): MotionSettings {
  if (motion.version === 2) return motion;
  return {
    version: 2, rotate: motion.rotate, colors: motion.colors, linked: true,
    rotationSpeed: motion.speed, colorSpeed: motion.speed,
    rotationPhase: motion.phase, colorPhase: motion.phase,
  };
}

export function isRenderStyle(value: unknown): value is RenderStyle {
  if (typeof value !== 'object' || value === null || Array.isArray(value)) return false;
  const style = value as Record<string, unknown>;
  return Object.keys(style).length === 5 &&
    typeof style.groutColor === 'string' && /^#[0-9a-f]{6}$/i.test(style.groutColor) &&
    typeof style.groutWidth === 'number' && Number.isFinite(style.groutWidth) &&
    style.groutWidth >= 0 && style.groutWidth <= 0.4 &&
    typeof style.gridVisible === 'boolean' &&
    typeof style.gridColor === 'string' && /^#[0-9a-f]{6}$/i.test(style.gridColor) &&
    typeof style.gridWidth === 'number' && Number.isFinite(style.gridWidth) &&
    style.gridWidth >= 0.25 && style.gridWidth <= 8;
}
