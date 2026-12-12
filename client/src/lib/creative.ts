import { AnimationPhases, CustomPalette, LegacyMotionSettings, MotionSettings, Point, Tile } from '@/types/tiling';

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

export function advanceAnimationPhases(phases: AnimationPhases, motion: MotionSettings, elapsedMs: number): AnimationPhases {
  const elapsed = elapsedMs / (ANIMATION_CYCLE_SECONDS * 1000);
  return {
    rotationPhase: (phases.rotationPhase + elapsed * motion.rotationSpeed) % 1,
    colorPhase: (phases.colorPhase + elapsed * motion.colorSpeed) % 1,
  };
}

export const CANVAS_FRAME_INTERVAL = 1000 / 30;

export function nextAnimationFrameDeadline(time: number, deadline: number, interval: number): number | null {
  // Display timestamps can land just short of an ideal fractional-frame deadline.
  if (time + 1 < deadline) return null;
  return (time - deadline >= interval ? time : deadline) + interval;
}

// Anchoring to the actual display time stops a slightly wrong refresh estimate from drifting.
export function nextRefreshAlignedDeadline(
  time: number,
  deadline: number,
  interval: number,
  refresh: number,
): number | null {
  return time + refresh / 2 < deadline ? null : time + interval;
}

export function displayRefreshInterval(callbackGaps: readonly number[]): number | null {
  const gaps = callbackGaps.filter((gap) => gap > 2 && gap < 50).sort((a, b) => a - b);
  return gaps.length >= 8 ? gaps[gaps.length >> 1] : null;
}

// A whole number of display refreshes closest to 60 fps keeps GPU frames evenly spaced.
export function gpuFrameInterval(refresh: number | null): number {
  if (!refresh) return 1000 / 60;
  return Math.max(1, Math.round(1000 / 60 / refresh)) * refresh;
}

export function animationFrameInterval(
  previous: number,
  renderTime: number,
  preparationFrame = false,
  minimum = CANVAS_FRAME_INTERVAL,
): number {
  const target = Math.max(minimum, renderTime * 1.5);
  return preparationFrame
    ? CANVAS_FRAME_INTERVAL
    : target > previous ? target : Math.max(target, previous * 0.8);
}

export function formatRotationTime(speed: number): string {
  const totalSeconds = Math.round(ANIMATION_CYCLE_SECONDS / speed);
  const hours = Math.floor(totalSeconds / 3600);
  const minutes = Math.floor((totalSeconds % 3600) / 60);
  const seconds = totalSeconds % 60;
  return [
    hours ? `${hours}h` : '',
    minutes ? `${minutes}m` : '',
    seconds ? `${seconds}s` : '',
  ].filter(Boolean).join(' ');
}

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

export function positionHash(p: Point): number {
  return positionHashAt(p.x, p.y);
}

export function positionHashAt(x: number, y: number): number {
  // Normalize subdivision noise before rounding at half-unit hash boundaries.
  const qx = Math.round(Math.round(x * 1e4) / 1e4 * 2);
  const qy = Math.round(Math.round(y * 1e4) / 1e4 * 2);
  let h = (Math.imul(qx, 73856093) ^ Math.imul(qy, 19349663)) >>> 0;
  h = Math.imul(h ^ (h >>> 13), 0x5bd1e995) >>> 0;
  return (h ^ (h >>> 15)) >>> 0;
}

function wrap(value: number): number {
  return ((value % 1) + 1) % 1;
}

function rgb(hex: string): number[] {
  return [1, 3, 5].map((offset) => parseInt(hex.slice(offset, offset + 2), 16));
}

function hex(channels: number[]): string {
  return `#${channels.map((channel) => Math.round(channel).toString(16).padStart(2, '0')).join('')}`;
}

export function customTileColor(palette: CustomPalette, tile: Tile, tileSize: number): string {
  return customTileColorAt(palette, tile.center.x, tile.center.y, tile.colorIndex, tileSize);
}

export function customTileColorAt(
  palette: CustomPalette, centerX: number, centerY: number, colorIndex: number | undefined, tileSize: number,
): string {
  const index = palette.mapping === 'shape' && colorIndex !== undefined
    ? colorIndex : positionHashAt(centerX, centerY);
  let position: number;
  if (palette.mapping === 'spatial') {
    const theta = palette.angle * Math.PI / 180;
    position = wrap((centerX * Math.cos(theta) + centerY * Math.sin(theta)) / (tileSize * palette.scale));
  } else if (palette.style === 'swatches') {
    return palette.colors[index % palette.colors.length];
  } else {
    position = palette.mapping === 'shape' && colorIndex !== undefined
      ? (index % palette.colors.length) / (palette.colors.length - 1)
      : index / 0xffffffff;
  }
  if (palette.style === 'swatches') {
    return palette.colors[Math.min(Math.floor(position * palette.colors.length), palette.colors.length - 1)];
  }
  const segment = position * (palette.colors.length - 1);
  const left = Math.min(Math.floor(segment), palette.colors.length - 2);
  const fraction = segment - left;
  const a = rgb(palette.colors[left]);
  const b = rgb(palette.colors[left + 1]);
  return hex(a.map((channel, i) => channel + (b[i] - channel) * fraction));
}

export function cycleTileColor(color: string, tile: Tile, motion: MotionSettings): string {
  return cycleTileColorAt(color, tile.center.x, tile.center.y, motion);
}

export function cycleTileColorAt(color: string, centerX: number, centerY: number, motion: MotionSettings): string {
  if (motion.colors === 'off') return color;
  const hsl = /^hsl\(([-.\d]+),\s*([.\d]+)%,\s*([.\d]+)%\)$/.exec(color);
  let hue: number;
  let saturation: number;
  let lightness: number;
  if (hsl) {
    hue = Number(hsl[1]) / 360;
    saturation = Number(hsl[2]) / 100;
    lightness = Number(hsl[3]) / 100;
  } else {
    const [r, g, b] = rgb(color).map((channel) => channel / 255);
    const max = Math.max(r, g, b);
    const min = Math.min(r, g, b);
    const delta = max - min;
    lightness = (max + min) / 2;
    saturation = delta === 0 ? 0 : delta / (1 - Math.abs(2 * lightness - 1));
    hue = delta === 0 ? 0 : max === r ? (g - b) / delta / 6
      : max === g ? ((b - r) / delta + 2) / 6 : ((r - g) / delta + 4) / 6;
  }
  const offset = motion.colors === 'staggered' ? positionHashAt(centerX, centerY) / 0x100000000 : 0;
  hue = wrap(hue + motion.colorPhase + offset);
  if (saturation === 0) {
    lightness = Math.max(0, Math.min(1, lightness + 0.2 * Math.sin(hue * 2 * Math.PI)));
  }
  const chroma = (1 - Math.abs(2 * lightness - 1)) * saturation;
  const x = chroma * (1 - Math.abs((hue * 6) % 2 - 1));
  const m = lightness - chroma / 2;
  const sector = Math.floor(hue * 6);
  const channels = sector === 0 ? [chroma, x, 0] : sector === 1 ? [x, chroma, 0]
    : sector === 2 ? [0, chroma, x] : sector === 3 ? [0, x, chroma]
    : sector === 4 ? [x, 0, chroma] : [chroma, 0, x];
  return hex(channels.map((channel) => (channel + m) * 255));
}
