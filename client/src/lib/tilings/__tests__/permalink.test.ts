import { describe, expect, it } from 'vitest';
import { INITIAL_STATE, isRenderStyle, readPermalink, writePermalink } from '@/lib/permalink';

describe('permalinks', () => {
  it('round-trips the complete view while preserving unrelated URL parts', () => {
    const state = {
      ...INITIAL_STATE,
      currentTiling: 'penrose' as const,
      zoomLevel: 4.2,
      panX: -123.456,
      panY: 87.5,
      colorScheme: 'sunset' as const,
      playing: true,
      animationSpeed: 'fast' as const,
      tileSize: 75,
      rotation: 135,
      renderStyle: {
        groutColor: '#101827',
        groutWidth: 0.2,
        gridVisible: false,
        gridColor: '#cbd5e1',
        gridWidth: 1.5,
      },
      patternParams: {
        truncationLevel: 0.45,
        triangleType: 'scalene' as const,
        hexOrientation: 'flat' as const,
        penroseType: 'P1' as const,
        iterations: 3,
        snubChirality: 'left' as const,
      },
    };
    const url = writePermalink(new URL('https://example.com/Tessella/?other=keep#section'), state);
    expect(url.pathname).toBe('/Tessella/');
    expect(url.searchParams.get('other')).toBe('keep');
    expect(url.hash).toBe('#section');
    expect(readPermalink(url.search)).toEqual({ state, invalid: [] });
  });

  it('reports invalid, duplicate, non-finite, and out-of-range values independently', () => {
    const result = readPermalink('?tiling=missing&zoom=Infinity&tileSize=&panX=1e100&iterations=2.5&hexOrientation=flat&hexOrientation=pointy&colorScheme=sunset');
    expect(result.invalid).toEqual(expect.arrayContaining(['tiling', 'zoom', 'tileSize', 'panX', 'iterations', 'hexOrientation']));
    expect(result.invalid).toHaveLength(6);
    expect(result.state.currentTiling).toBe(INITIAL_STATE.currentTiling);
    expect(result.state.zoomLevel).toBe(INITIAL_STATE.zoomLevel);
    expect(result.state.patternParams.hexOrientation).toBe('pointy');
    expect(result.state.colorScheme).toBe('sunset');
  });

  it('accepts defaults and the full zoom range used by the canvas', () => {
    expect(readPermalink('').state).toEqual(INITIAL_STATE);
    expect(readPermalink('?zoom=5').state.zoomLevel).toBe(5);
  });

  it('round-trips bounded custom palette and motion settings', () => {
    const state = {
      ...INITIAL_STATE,
      colorScheme: 'custom' as const,
      customPalette: { ...INITIAL_STATE.customPalette, colors: ['#112233', '#abcdef'], style: 'gradient' as const, mapping: 'spatial' as const },
      motion: { ...INITIAL_STATE.motion, rotate: true, colors: 'staggered' as const,
        rotationPhase: 0.25, colorPhase: 0.5, rotationSpeed: 2, colorSpeed: 0.1 },
    };
    const url = writePermalink(new URL('https://example.com/'), state);
    expect(readPermalink(url.search)).toEqual({ state, invalid: [] });
  });

  it('round-trips very slow animation and rejects speeds below the minimum', () => {
    const state = { ...INITIAL_STATE, motion: { ...INITIAL_STATE.motion, rotationSpeed: 0.0001 } };
    const url = writePermalink(new URL('https://example.com/'), state);
    expect(readPermalink(url.search)).toEqual({ state, invalid: [] });
    const invalid = new URLSearchParams({ motion: JSON.stringify({ ...state.motion, rotationSpeed: 0.00009 }) });
    expect(readPermalink(invalid.toString()).invalid).toEqual(['motion']);
  });

  it('restores legacy shared timing and rejects inconsistent linked timing', () => {
    const legacy = { version: 1, rotate: true, colors: 'sync', speed: 0.1, phase: 0.25 };
    const result = readPermalink(new URLSearchParams({ motion: JSON.stringify(legacy) }).toString());
    expect(result.invalid).toEqual([]);
    expect(result.state.motion).toEqual({
      version: 2, rotate: true, colors: 'sync', linked: true,
      rotationSpeed: 0.1, colorSpeed: 0.1, rotationPhase: 0.25, colorPhase: 0.25,
    });
    const inconsistent = { ...result.state.motion, colorPhase: 0.5 };
    expect(readPermalink(new URLSearchParams({ motion: JSON.stringify(inconsistent) }).toString()).invalid).toEqual(['motion']);
  });

  it('rejects invalid and oversized custom settings without losing valid settings', () => {
    const params = new URLSearchParams({
      colorScheme: 'custom',
      customPalette: JSON.stringify({ ...INITIAL_STATE.customPalette, colors: ['red', '#ffffff'] }),
      motion: 'x'.repeat(513),
      zoom: '2',
    });

    const result = readPermalink(params.toString());
    expect(result.invalid).toEqual(['customPalette', 'motion']);
    expect(result.state.customPalette).toEqual(INITIAL_STATE.customPalette);
    expect(result.state.zoomLevel).toBe(2);
    const unknownVersion = new URLSearchParams({ motion: JSON.stringify({ ...INITIAL_STATE.motion, version: 3 }) });
    expect(readPermalink(unknownVersion.toString()).invalid).toEqual(['motion']);
  });

  it('round-trips playback and reports invalid playback values', () => {
    const playing = { ...INITIAL_STATE, playing: true };
    const url = writePermalink(new URL('https://example.com/'), playing);
    expect(url.searchParams.get('playing')).toBe('true');
    expect(readPermalink(url.search)).toEqual({ state: playing, invalid: [] });
    const invalid = readPermalink('?playing=yes&zoom=2');
    expect(invalid.state.playing).toBe(false);
    expect(invalid.invalid).toEqual(['playing']);
  });

  it('validates bounded render style settings', () => {
    expect(isRenderStyle(INITIAL_STATE.renderStyle)).toBe(true);
    expect(isRenderStyle({ ...INITIAL_STATE.renderStyle, groutColor: 'red' })).toBe(false);
    expect(isRenderStyle({ ...INITIAL_STATE.renderStyle, groutWidth: 0.41 })).toBe(false);
    expect(isRenderStyle({ ...INITIAL_STATE.renderStyle, gridWidth: 0 })).toBe(false);
    expect(isRenderStyle({ ...INITIAL_STATE.renderStyle, extra: true })).toBe(false);
  });
});
