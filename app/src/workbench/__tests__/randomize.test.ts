import { afterEach, describe, expect, it, vi } from 'vitest';
import { INITIAL_STATE } from '@/tilings/scene/state';
import { randomizeTiling } from '../randomize';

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

  it('chooses a different valid slider step', () => {
    vi.spyOn(Math, 'random').mockReturnValue(0.99);
    const state = { ...INITIAL_STATE, currentTiling: 'truncated-square' as const };
    const result = randomizeTiling(state);
    expect(result.patternParams?.truncationLevel).toBe(0.95);
  });

});
