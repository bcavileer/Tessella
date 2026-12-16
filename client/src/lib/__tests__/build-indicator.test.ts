import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest';
import { createBuildIndicator } from '@/lib/build-indicator';

beforeEach(() => vi.useFakeTimers());
afterEach(() => vi.useRealTimers());

describe('build indicator', () => {
  it('does not show for short builds and shows after 300 ms for long builds', () => {
    const changed = vi.fn();
    const indicator = createBuildIndicator(changed);
    indicator.update(true, false);
    vi.advanceTimersByTime(299);
    expect(changed).not.toHaveBeenCalled();
    indicator.update(false, false);
    vi.advanceTimersByTime(300);
    expect(changed).not.toHaveBeenCalled();
    indicator.update(true, false);
    vi.advanceTimersByTime(300);
    expect(changed).toHaveBeenLastCalledWith(true);
    indicator.update(false, false);
    expect(changed).toHaveBeenLastCalledWith(false);
  });

  it('stays visible across brief animation gaps and hides when the animation becomes idle', () => {
    const changed = vi.fn();
    const indicator = createBuildIndicator(changed);
    indicator.update(true, true);
    vi.advanceTimersByTime(300);
    indicator.update(false, true);
    vi.advanceTimersByTime(100);
    indicator.update(true, true);
    vi.advanceTimersByTime(200);
    expect(changed.mock.calls).toEqual([[true]]);
    indicator.update(false, true);
    vi.advanceTimersByTime(150);
    expect(changed.mock.calls).toEqual([[true], [false]]);
  });

  it('clears pending timers on cancellation, pause, or disposal', () => {
    const changed = vi.fn();
    const indicator = createBuildIndicator(changed);
    indicator.update(true, true);
    indicator.update(false, false);
    vi.advanceTimersByTime(300);
    expect(changed).not.toHaveBeenCalled();
    indicator.update(true, true);
    vi.advanceTimersByTime(300);
    indicator.update(false, true);
    indicator.update(false, false);
    expect(changed.mock.calls).toEqual([[true], [false]]);
    indicator.update(true, true);
    indicator.dispose();
    vi.advanceTimersByTime(500);
    expect(changed.mock.calls).toEqual([[true], [false]]);
  });
});
