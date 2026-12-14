import { describe, expect, it } from 'vitest';
import { generateGeometryAsync, getTileColor, renderRotation } from '@/lib/tilings/tiling-algorithms';
import { ColorScheme, Tile } from '@/types/tiling';
import { DEFAULT_MOTION, DEFAULT_PALETTE, advanceAnimationPhases, animationFrameInterval, customTileColor, displayRefreshInterval, gpuFrameInterval, nextRefreshAlignedDeadline, cycleTileColor, formatRotationTime, nextAnimationFrameDeadline, positionHash } from '@/lib/creative';
import { INITIAL_STATE } from '@/lib/permalink';
import { bbox, boundsIntersect } from '@/lib/tilings/geometry';

describe('tile colors', () => {
  it('keeps position hashes stable across floating-point noise at rounding boundaries', () => {
    expect(positionHash({ x: 100.25 - 1e-10, y: -80.25 }))
      .toBe(positionHash({ x: 100.25 + 1e-10, y: -80.25 }));
    expect(positionHash({ x: -100.25, y: -80.25 - 1e-10 }))
      .toBe(positionHash({ x: -100.25, y: -80.25 + 1e-10 }));
  });

  it('formats the rotation time across the animation speed range', () => {
    expect(formatRotationTime(0.0001)).toBe('33h 20m');
    expect(formatRotationTime(0.01)).toBe('20m');
    expect(formatRotationTime(1)).toBe('12s');
    expect(formatRotationTime(3)).toBe('4s');
  });

  it('returns a color for positions whose hash would otherwise be negative', () => {
    const tile: Tile = { center: { x: 60, y: 20 }, vertices: [] };
    const palettes: ColorScheme[] = ['default', 'pastel', 'ocean', 'sunset', 'forest', 'neon', 'earth'];
    for (const palette of palettes) {
      expect(getTileColor(palette, tile), palette).toMatch(/^#[0-9a-f]{6}$/i);
    }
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

  it('advances rotation and color phases at independent speeds', () => {
    const phases = { rotationPhase: 0.1, colorPhase: 0.2 };
    const result = advanceAnimationPhases(phases, { ...DEFAULT_MOTION, rotationSpeed: 0.5, colorSpeed: 2 }, 1200);
    expect(result.rotationPhase).toBeCloseTo(0.15);
    expect(result.colorPhase).toBeCloseTo(0.4);
  });

  it('paces animation steadily at 30 fps on a 60 Hz display without catch-up bursts', () => {
    const interval = 1000 / 30;
    let deadline = 0;
    const frames: number[] = [];
    for (let frame = 0; frame < 120; frame++) {
      const time = frame * 1000 / 60;
      const next = nextAnimationFrameDeadline(time, deadline, interval);
      if (next !== null) {
        frames.push(time);
        deadline = next;
      }
    }
    expect(frames).toHaveLength(60);
    for (let i = 1; i < frames.length; i++) {
      expect(frames[i] - frames[i - 1]).toBeCloseTo(interval, 5);
    }
    expect(nextAnimationFrameDeadline(200, 33, interval)).toBeCloseTo(200 + interval, 5);
    expect(nextAnimationFrameDeadline(216, 200 + interval, interval)).toBeNull();
  });

  it('paces GPU frames at an even number of display refreshes near 60 fps', () => {
    expect(1000 / gpuFrameInterval(1000 / 144)).toBeCloseTo(72);
    expect(1000 / gpuFrameInterval(1000 / 120)).toBeCloseTo(60);
    expect(1000 / gpuFrameInterval(1000 / 60)).toBeCloseTo(60);
    expect(1000 / gpuFrameInterval(1000 / 165)).toBeCloseTo(55);
    expect(gpuFrameInterval(null)).toBeCloseTo(1000 / 60);
    expect(displayRefreshInterval([6.9, 7, 6.9, 6.95, 300, 6.9, 0.5, 7, 6.9, 6.9])).toBeCloseTo(6.9);
    expect(displayRefreshInterval([6.9, 7])).toBeNull();

    const refresh = 1000 / 144;
    for (const estimate of [refresh * 0.99, refresh * 1.01]) {
      const interval = gpuFrameInterval(estimate);
      let deadline = 0;
      const frames: number[] = [];
      for (let frame = 0; frame < 1440; frame++) {
        const time = frame * refresh;
        const next = nextRefreshAlignedDeadline(time, deadline, interval, estimate);
        if (next !== null) {
          frames.push(time);
          deadline = next;
        }
      }
      expect(frames).toHaveLength(720);
      for (let i = 1; i < frames.length; i++) expect(frames[i] - frames[i - 1]).toBeCloseTo(2 * refresh, 5);
    }
    expect(nextRefreshAlignedDeadline(100, 50, 1000 / 72, refresh)).toBeCloseTo(100 + 1000 / 72);
  });

  it('keeps the 30 fps floor for Canvas while GPU frames may go faster', () => {
    expect(animationFrameInterval(1000 / 30, 0.2)).toBe(1000 / 30);
    let gpu = 1000 / 30;
    for (let i = 0; i < 10; i++) gpu = animationFrameInterval(gpu, 0.2, false, 1000 / 72);
    expect(gpu).toBeCloseTo(1000 / 72);
  });

  it('slows for expensive frames and recovers when rendering becomes cheaper', () => {
    const normal = 1000 / 30;
    expect(animationFrameInterval(normal, 5)).toBe(normal);
    const slow = animationFrameInterval(normal, 100);
    expect(slow).toBe(150);
    expect(animationFrameInterval(slow, 100)).toBe(slow);
    let recovered = slow;
    for (let i = 0; i < 10; i++) recovered = animationFrameInterval(recovered, 5);
    expect(recovered).toBe(normal);
    expect(animationFrameInterval(2500, 1800, true)).toBe(normal);
  });

  it('keeps animated geometry independent of rotation phase', async () => {
    const state = {
      ...INITIAL_STATE,
      currentTiling: 'penrose' as const,
      motion: { ...DEFAULT_MOTION, rotate: true, rotationPhase: 0.1 },
    };
    const next = { ...state, motion: { ...state.motion, rotationPhase: 0.8 } };
    expect(renderRotation(next)).toBe(288);
    expect(await generateGeometryAsync('penrose', next, 200, 150))
      .toEqual(await generateGeometryAsync('penrose', state, 200, 150));
  });

  it.each(['P2', 'P3'] as const)('preserves visible %s tiles when animation is enabled', async (penroseType) => {
    const state = {
      ...INITIAL_STATE,
      patternParams: { ...INITIAL_STATE.patternParams, penroseType },
    };
    const width = 400;
    const height = 300;
    const visible = { minX: 0, minY: 0, maxX: width, maxY: height };
    const onScreen = (scene: Awaited<ReturnType<typeof generateGeometryAsync>>) =>
      scene.filter(({ tile }) => boundsIntersect(bbox(tile.vertices), visible));
    const still = onScreen(await generateGeometryAsync('penrose', state, width, height, width * 0.75, height * 0.75));
    const rotated = onScreen(await generateGeometryAsync('penrose', {
      ...state, motion: { ...DEFAULT_MOTION, rotate: true },
    }, width, height));
    const cycling = onScreen(await generateGeometryAsync('penrose', {
      ...state, motion: { ...DEFAULT_MOTION, colors: 'sync' },
    }, width, height));
    expect(rotated).toEqual(still);
    expect(cycling).toEqual(still);
  });
});
