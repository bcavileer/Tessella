import { describe, expect, it } from 'vitest';
import { advanceAnimationPhases } from '../motion';
import { DEFAULT_MOTION } from '../state';

describe('animation phases', () => {
  it('advances rotation and color phases at independent speeds', () => {
    const phases = { rotationPhase: 0.1, colorPhase: 0.2 };
    const result = advanceAnimationPhases(phases, { ...DEFAULT_MOTION, rotationSpeed: 0.5, colorSpeed: 2 }, 1200);
    expect(result.rotationPhase).toBeCloseTo(0.15);
    expect(result.colorPhase).toBeCloseTo(0.4);
  });

});
