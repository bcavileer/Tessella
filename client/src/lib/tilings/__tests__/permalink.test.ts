import { describe, expect, it } from 'vitest';
import { INITIAL_STATE, isRenderStyle, readPermalink, writePermalink } from '@/lib/permalink';

describe('permalinks', () => {
  it('round-trips the current view while preserving unrelated URL parts', () => {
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
    expect(readPermalink(url.search)).toEqual({
      state: {
        ...state,
        patternParams: { ...INITIAL_STATE.patternParams, penroseType: 'P1', iterations: 3 },
      },
      invalid: [],
    });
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
    expect(writePermalink(new URL('https://example.com/'), INITIAL_STATE).search).toBe('');
  });

  it('discards pan values outside the supported range and reports them', () => {
    const result = readPermalink('?panX=1000000001&panY=-1000000000');
    expect(result.invalid).toEqual(['panX']);
    expect(result.state.panX).toBe(0);
    expect(result.state.panY).toBe(-1e9);
  });

  it('round-trips custom palette and motion without animation positions', () => {
    const state = {
      ...INITIAL_STATE,
      colorScheme: 'custom' as const,
      customPalette: { ...INITIAL_STATE.customPalette, colors: ['#112233', '#abcdef'], style: 'gradient' as const, mapping: 'spatial' as const },
      motion: { ...INITIAL_STATE.motion, rotate: true, colors: 'staggered' as const,
        rotationPhase: 0.25, colorPhase: 0.5, rotationSpeed: 2, colorSpeed: 0.1 },
    };
    const url = writePermalink(new URL('https://example.com/'), state);
    expect(readPermalink(url.search)).toEqual({
      state: { ...state, motion: { ...state.motion, rotationPhase: 0, colorPhase: 0 } },
      invalid: [],
    });
    expect(JSON.parse(url.searchParams.get('motion')!)).not.toHaveProperty('rotationPhase');
    expect(JSON.parse(url.searchParams.get('motion')!)).not.toHaveProperty('colorPhase');
  });

  it('round-trips very slow animation and rejects speeds below the minimum', () => {
    const state = { ...INITIAL_STATE, motion: { ...INITIAL_STATE.motion, rotationSpeed: 0.0001 } };
    const url = writePermalink(new URL('https://example.com/'), state);
    expect(readPermalink(url.search)).toEqual({ state, invalid: [] });
    const invalid = new URLSearchParams({ motion: JSON.stringify({ rotationSpeed: 0.00009 }) });
    expect(readPermalink(invalid.toString()).invalid).toEqual(['motion']);
  });

  it('rejects inconsistent linked timing', () => {
    const inconsistent = { linked: true, rotationSpeed: 0.1 };
    expect(readPermalink(new URLSearchParams({ motion: JSON.stringify(inconsistent) }).toString()).invalid).toEqual(['motion']);
  });

  it('omits inactive pattern settings and deletes stale or reset parameters', () => {
    const state = {
      ...INITIAL_STATE,
      patternParams: { ...INITIAL_STATE.patternParams, hexOrientation: 'flat' as const, penroseType: 'P2' as const },
      renderStyle: { ...INITIAL_STATE.renderStyle, gridWidth: 2 },
    };
    const url = writePermalink(new URL('https://example.com/?renderer=canvas&zoom=3&penroseType=P2&other=keep#top'), state);
    expect(url.searchParams.get('hexOrientation')).toBe('flat');
    expect(JSON.parse(url.searchParams.get('renderStyle')!)).toEqual({ gridWidth: 2 });
    expect(url.searchParams.has('penroseType')).toBe(false);
    expect(url.searchParams.has('zoom')).toBe(false);
    expect(url.searchParams.has('renderer')).toBe(false);
    expect(url.searchParams.get('other')).toBe('keep');
    expect(url.hash).toBe('#top');
  });

  it('shares handedness for snub-hexagonal', () => {
    const state = { ...INITIAL_STATE, currentTiling: 'snub-hexagonal' as const, patternParams: { ...INITIAL_STATE.patternParams, snubChirality: 'left' as const } };
    const url = writePermalink(new URL('https://example.com/'), state);
    expect(readPermalink(url.search).state.patternParams.snubChirality).toBe('left');
  });

  it('canonicalizes settings the selected tiling does not use', () => {
    const result = readPermalink('?tiling=snub-square&snubChirality=left&triangleType=scalene');
    expect(result.invalid).toEqual([]);
    expect(result.state.patternParams).toEqual(INITIAL_STATE.patternParams);
    expect(writePermalink(new URL('https://example.com/'), result.state).search).toBe('?tiling=snub-square');
  });

  it('round-trips Ammann-Beenker construction and window shifts', () => {
    const state = {
      ...INITIAL_STATE,
      currentTiling: 'ammann-beenker' as const,
      patternParams: { ...INITIAL_STATE.patternParams, ammannConstruction: 'multigrid' as const,
        phasonX: 2500, phasonY: -1200 },
    };
    const url = writePermalink(new URL('https://example.com/'), state);
    expect(readPermalink(url.search)).toEqual({ state, invalid: [] });
    expect(readPermalink('?tiling=ammann-beenker').state.patternParams.ammannConstruction)
      .toBe('cut-and-project');
    expect(readPermalink('?phasonX=1.5&phasonY=10001&ammannConstruction=other').invalid)
      .toEqual(expect.arrayContaining(['phasonX', 'phasonY', 'ammannConstruction']));
    expect(readPermalink('?phasonX=1').invalid).toEqual(['phasonX']);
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
