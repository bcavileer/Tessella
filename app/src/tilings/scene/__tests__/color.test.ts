import { describe, expect, it } from 'vitest';
import type { Tile } from '@/tilings/generate/polygon';
import { customTileColor, cycleTileColor, positionHash } from '../color';
import { DEFAULT_MOTION, DEFAULT_PALETTE } from '../state';

describe('tile colors', () => {
  it('keeps position hashes stable across floating-point noise at rounding boundaries', () => {
    expect(positionHash({ x: 100.25 - 1e-10, y: -80.25 }))
      .toBe(positionHash({ x: 100.25 + 1e-10, y: -80.25 }));
    expect(positionHash({ x: -100.25, y: -80.25 - 1e-10 }))
      .toBe(positionHash({ x: -100.25, y: -80.25 + 1e-10 }));
  });

  it('maps shape classes and interpolates spatial gradients consistently in world space', () => {
    const tile: Tile = { center: { x: 100, y: 0 }, vertices: [], colorIndex: 1 };
    const palette = { ...DEFAULT_PALETTE, colors: ['#000000', '#ffffff'], mapping: 'shape' as const };
    expect(customTileColor(palette, tile, 100)).toBe('#ffffff');
    expect(customTileColor({ ...palette, mapping: 'spatial', style: 'gradient', scale: 4 }, tile, 100)).toBe('#404040');
    expect(customTileColor({ ...palette, mapping: 'spatial', style: 'gradient', scale: 4 }, { ...tile, center: { x: -300, y: 0 } }, 100)).toBe('#404040');
  });

  it('cycles hues smoothly and gives stable per-tile offsets', () => {
    const tile: Tile = { center: { x: 60, y: 20 }, vertices: [] };
    const sync = { ...DEFAULT_MOTION, colors: 'sync' as const, colorPhase: 1 / 3 };
    expect(cycleTileColor('#ff0000', tile, sync)).toBe('#00ff00');
    expect(cycleTileColor('#808080', tile, sync)).not.toBe('#808080');
    const staggered = { ...sync, colors: 'staggered' as const };
    expect(cycleTileColor('#ff0000', tile, staggered)).toBe(cycleTileColor('#ff0000', tile, staggered));
    expect(cycleTileColor('#ff0000', tile, staggered)).not.toBe(cycleTileColor('#ff0000', { ...tile, center: { x: 100, y: 20 } }, staggered));
  });

});
