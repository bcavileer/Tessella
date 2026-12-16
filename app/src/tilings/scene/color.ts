import type { Point, Tile } from '@/tilings/generate/polygon';
import type { ColorScheme, CustomPalette, MotionSettings, RenderOptions } from './state';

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

export function sceneTileColor(options: RenderOptions, tile: Tile): string {
  return sceneTileColorAt(options, tile.center.x, tile.center.y, tile.colorIndex);
}

export function sceneTileColorAt(
  options: RenderOptions, centerX: number, centerY: number, colorIndex?: number,
): string {
  let color: string;
  if (options.colorScheme === 'custom') {
    if (!options.customPalette) throw new Error('Custom palette settings are required');
    color = customTileColorAt(options.customPalette, centerX, centerY, colorIndex, options.tileSize);
  } else {
    color = getTileColorAt(options.colorScheme, centerX, centerY, colorIndex);
  }
  return options.motion ? cycleTileColorAt(color, centerX, centerY, options.motion) : color;
}

export function getTileColor(colorScheme: ColorScheme, tile: Tile): string {
  return getTileColorAt(colorScheme, tile.center.x, tile.center.y, tile.colorIndex);
}

export function getTileColorAt(
  colorScheme: ColorScheme, centerX: number, centerY: number, colorIndex?: number,
): string {
  // Shape-class index when the generator provides one (e.g. thick vs thin
  // Penrose rhombi); otherwise a stable position-based hash.
  const index = colorIndex !== undefined ? colorIndex : positionHashAt(centerX, centerY);
  switch (colorScheme) {
    case 'custom':
      throw new Error('Custom palette settings are required');
    case 'rainbow': {
      const hue = (index * 137.508) % 360; // golden angle
      return `hsl(${hue}, 70%, 85%)`;
    }
    case 'monochrome': {
      const lightness = 50 + (index % 5) * 10;
      return `hsl(0, 0%, ${lightness}%)`;
    }
    case 'pastel': {
      const pastelColors = ['#FFB3BA', '#BAFFC9', '#BAE1FF', '#FFFFBA', '#FFDFBA'];
      return pastelColors[index % pastelColors.length];
    }
    case 'ocean': {
      const oceanColors = ['#0077BE', '#00A8CC', '#7BC8F6', '#4F94CD', '#5F9EA0'];
      return oceanColors[index % oceanColors.length];
    }
    case 'sunset': {
      const sunsetColors = ['#FF6B35', '#F7931E', '#FFD23F', '#FE7F2D', '#FCCA46'];
      return sunsetColors[index % sunsetColors.length];
    }
    case 'forest': {
      const forestColors = ['#228B22', '#32CD32', '#90EE90', '#98FB98', '#00FF7F'];
      return forestColors[index % forestColors.length];
    }
    case 'neon': {
      const neonColors = ['#FF0080', '#00FFFF', '#FFFF00', '#FF8000', '#8000FF'];
      return neonColors[index % neonColors.length];
    }
    case 'earth': {
      const earthColors = ['#8B4513', '#D2691E', '#CD853F', '#DEB887', '#F4A460'];
      return earthColors[index % earthColors.length];
    }
    case 'gradient': {
      const gradientHue = 240 - (index % 20) * 12; // blue to red
      return `hsl(${gradientHue}, 70%, 75%)`;
    }
    default: {
      // Default: light blue shades varying slightly by shape class/position.
      const defaultShades = ['#E3F2FD', '#D0E8FA', '#BBDEFB', '#DBEDFC'];
      return defaultShades[index % defaultShades.length];
    }
  }
}
