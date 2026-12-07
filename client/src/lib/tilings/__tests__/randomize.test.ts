import { afterEach, describe, expect, it, vi } from 'vitest';
import { INITIAL_STATE } from '@/lib/permalink';
import { randomizeTiling } from '@/lib/randomize';

afterEach(() => vi.restoreAllMocks());

describe('randomizeTiling', () => {
  it('changes the selected tiling parameters and color without changing the view', () => {
    vi.spyOn(Math, 'random').mockReturnValue(0);
    const state = { ...INITIAL_STATE, panX: 120, zoomLevel: 2 };
    const result = randomizeTiling(state);
    expect(result.colorScheme).not.toBe(state.colorScheme);
    expect(result.patternParams?.hexOrientation).toBe('flat');
    expect(result.patternParams?.penroseType).toBe(state.patternParams.penroseType);
    expect(result).not.toHaveProperty('currentTiling');
    expect(result).not.toHaveProperty('panX');
    expect(result).not.toHaveProperty('zoomLevel');
  });

  it('changes color even when the selected tiling has no pattern controls', () => {
    vi.spyOn(Math, 'random').mockReturnValue(0);
    const state = { ...INITIAL_STATE, currentTiling: 'square' as const };
    const result = randomizeTiling(state);
    expect(result.colorScheme).not.toBe(state.colorScheme);
    expect(result.patternParams).toEqual(state.patternParams);
  });

  it('chooses a different valid slider step', () => {
    vi.spyOn(Math, 'random').mockReturnValue(0.99);
    const state = { ...INITIAL_STATE, currentTiling: 'truncated-square' as const };
    const result = randomizeTiling(state);
    expect(result.patternParams?.truncationLevel).toBe(0.95);
  });

  it('randomizes every render-style setting through a valid coordinated preset', () => {
    vi.spyOn(Math, 'random').mockReturnValue(0.99);
    const state = {
      ...INITIAL_STATE,
      renderStyle: {
        groutColor: '#111111',
        groutWidth: 0.3,
        gridVisible: false,
        gridColor: '#222222',
        gridWidth: 4,
      },
    };
    const result = randomizeTiling(state);
    expect(result.renderStyle).not.toEqual(state.renderStyle);
    expect(result.renderStyle?.groutColor).toMatch(/^#[0-9a-f]{6}$/i);
    expect(result.renderStyle?.gridColor).toMatch(/^#[0-9a-f]{6}$/i);
    expect(result.renderStyle?.groutWidth).toBeGreaterThanOrEqual(0);
    expect(result.renderStyle?.groutWidth).toBeLessThanOrEqual(0.4);
    expect(result.renderStyle?.gridWidth).toBeGreaterThanOrEqual(0.25);
    expect(result.renderStyle?.gridWidth).toBeLessThanOrEqual(8);
  });
});
