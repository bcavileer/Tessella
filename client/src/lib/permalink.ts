import { AnimationSpeed, ColorScheme, PatternParameters, RenderStyle, TilingState, TilingType } from '@/types/tiling';
import { getTiling, TILING_REGISTRY } from '@/lib/tilings';
import { DEFAULT_MOTION, DEFAULT_PALETTE, isCustomPalette, isMotionSettings } from '@/lib/creative';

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
const allColorSchemes: ColorScheme[] = [...COLOR_SCHEMES, 'custom'];
const speeds: AnimationSpeed[] = ['slow', 'normal', 'fast', 'instant'];
const tilings: TilingType[] = TILING_REGISTRY.map((entry) => entry.id);

function activePatternKeys(tiling: TilingType): Set<keyof PatternParameters> {
  return new Set(getTiling(tiling).controls.map((control) => control.key));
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

export function readPermalink(search: string): { state: TilingState; invalid: string[] } {
  const params = new URLSearchParams(search);
  const invalid: string[] = [];

  function value(key: string): string | null {
    const values = params.getAll(key);
    if (values.length > 1) {
      invalid.push(key);
      return null;
    }
    return values[0] ?? null;
  }

  function choice<T extends string>(key: string, choices: readonly T[], fallback: T): T {
    const raw = value(key);
    if (raw === null) return fallback;
    const selected = choices.find((item) => item === raw);
    if (selected !== undefined) return selected;
    invalid.push(key);
    return fallback;
  }

  function number(key: string, fallback: number, min: number, max: number, integer = false, step?: number): number {
    const raw = value(key);
    if (raw === null) return fallback;
    const parsed = Number(raw);
    if (raw.trim() !== '' && Number.isFinite(parsed) && parsed >= min && parsed <= max &&
        (!integer || Number.isInteger(parsed)) && (step === undefined || (parsed - min) % step === 0)) return parsed;
    invalid.push(key);
    return fallback;
  }

  function structured<T extends object>(key: string, fallback: T, isValid: (value: unknown) => boolean, excluded: string[] = []): T {
    const raw = value(key);
    if (raw === null) return fallback;
    if (raw.length <= 512) {
      try {
        const parsed: unknown = JSON.parse(raw);
        if (typeof parsed === 'object' && parsed !== null && !Array.isArray(parsed) &&
            Object.keys(parsed).every((field) => Object.hasOwn(fallback, field) && !excluded.includes(field))) {
          const merged = { ...fallback, ...parsed };
          if (isValid(merged)) return merged;
        }
      } catch (error) {
        if (!(error instanceof SyntaxError)) throw error;
      }
    }
    invalid.push(key);
    return fallback;
  }

  const currentTiling = choice('tiling', tilings, INITIAL_STATE.currentTiling);
  const defaults = INITIAL_STATE.patternParams;
  const parsedParams: PatternParameters = {
    truncationLevel: number('truncationLevel', defaults.truncationLevel!, 0, 1),
    triangleType: choice('triangleType', ['equilateral', 'isosceles', 'scalene'] as const, defaults.triangleType!),
    hexOrientation: choice('hexOrientation', ['pointy', 'flat'] as const, defaults.hexOrientation!),
    penroseType: choice('penroseType', ['P1', 'P2', 'P3'] as const, defaults.penroseType!),
    iterations: number('iterations', defaults.iterations!, 1, 7, true),
    snubChirality: choice('snubChirality', ['left', 'right'] as const, defaults.snubChirality!),
    ammannConstruction: choice('ammannConstruction', ['cut-and-project', 'multigrid'] as const, defaults.ammannConstruction!),
    phasonX: number('phasonX', defaults.phasonX!, -10000, 10000, true, 100),
    phasonY: number('phasonY', defaults.phasonY!, -10000, 10000, true, 100),
  };
  // Settings the tiling does not use take their defaults, matching what writePermalink emits.
  const activeKeys = activePatternKeys(currentTiling);
  const patternParams = Object.fromEntries(Object.entries(parsedParams).map(([key, item]) =>
    [key, activeKeys.has(key as keyof PatternParameters) ? item : defaults[key as keyof PatternParameters]])) as PatternParameters;
  return {
    state: {
      ...INITIAL_STATE,
      currentTiling,
      zoomLevel: number('zoom', INITIAL_STATE.zoomLevel, 0.1, 5),
      panX: number('panX', INITIAL_STATE.panX, -1e9, 1e9),
      panY: number('panY', INITIAL_STATE.panY, -1e9, 1e9),
      colorScheme: choice('colorScheme', allColorSchemes, INITIAL_STATE.colorScheme),
      customPalette: structured('customPalette', INITIAL_STATE.customPalette, isCustomPalette),
      motion: structured('motion', INITIAL_STATE.motion, isMotionSettings, ['version', 'rotationPhase', 'colorPhase']),
      playing: choice('playing', ['true', 'false'], 'false') === 'true',
      renderStyle: structured('renderStyle', INITIAL_STATE.renderStyle, isRenderStyle),
      animationSpeed: choice('animationSpeed', speeds, INITIAL_STATE.animationSpeed),
      tileSize: number('tileSize', INITIAL_STATE.tileSize, 10, 100),
      rotation: number('rotation', INITIAL_STATE.rotation, 0, 360),
      rotationCenter: choice('rotationCenter', ['pattern', 'view'] as const, INITIAL_STATE.rotationCenter),
      patternParams,
    },
    invalid,
  };
}

export function writePermalink(url: URL, state: TilingState): URL {
  const result = new URL(url);
  result.searchParams.delete('renderer');
  const values = {
    tiling: [state.currentTiling, INITIAL_STATE.currentTiling],
    zoom: [state.zoomLevel, INITIAL_STATE.zoomLevel],
    panX: [state.panX, INITIAL_STATE.panX],
    panY: [state.panY, INITIAL_STATE.panY],
    colorScheme: [state.colorScheme, INITIAL_STATE.colorScheme],
    animationSpeed: [state.animationSpeed, INITIAL_STATE.animationSpeed],
    playing: [state.playing, INITIAL_STATE.playing],
    tileSize: [state.tileSize, INITIAL_STATE.tileSize],
    rotation: [state.rotation, INITIAL_STATE.rotation],
    rotationCenter: [state.rotationCenter, INITIAL_STATE.rotationCenter],
  };
  for (const [key, [value, fallback]] of Object.entries(values)) {
    if (value === fallback) result.searchParams.delete(key);
    else result.searchParams.set(key, String(value));
  }
  const activeKeys = activePatternKeys(state.currentTiling);
  for (const key of Object.keys(INITIAL_STATE.patternParams) as (keyof PatternParameters)[]) {
    const value = state.patternParams[key];
    if (!activeKeys.has(key) || value === undefined || value === INITIAL_STATE.patternParams[key]) {
      result.searchParams.delete(key);
    } else {
      result.searchParams.set(key, String(value));
    }
  }
  for (const [key, value, fallback] of [
    ['customPalette', state.customPalette, DEFAULT_PALETTE],
    ['motion', state.motion, DEFAULT_MOTION],
    ['renderStyle', state.renderStyle, INITIAL_STATE.renderStyle],
  ] as const) {
    const differences = Object.fromEntries(Object.entries(value).filter(([field, item]) =>
      field !== 'version' && field !== 'rotationPhase' && field !== 'colorPhase' &&
      JSON.stringify(item) !== JSON.stringify(fallback[field as keyof typeof fallback])));
    if (Object.keys(differences).length === 0) result.searchParams.delete(key);
    else result.searchParams.set(key, JSON.stringify(differences));
  }
  return result;
}
