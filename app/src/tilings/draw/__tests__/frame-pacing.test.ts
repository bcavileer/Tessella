import { describe, expect, it } from 'vitest';
import {
  animationFrameInterval, displayRefreshInterval, gpuFrameInterval, nextAnimationFrameDeadline, nextRefreshAlignedDeadline,
} from '../frame-pacing';

describe('frame pacing', () => {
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

});
