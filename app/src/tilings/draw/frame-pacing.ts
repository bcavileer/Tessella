export const CANVAS_FRAME_INTERVAL = 1000 / 30;

export function nextAnimationFrameDeadline(time: number, deadline: number, interval: number): number | null {
  // Display timestamps can land just short of an ideal fractional-frame deadline.
  if (time + 1 < deadline) return null;
  return (time - deadline >= interval ? time : deadline) + interval;
}

// Anchoring to the actual display time stops a slightly wrong refresh estimate from drifting.
export function nextRefreshAlignedDeadline(
  time: number,
  deadline: number,
  interval: number,
  refresh: number,
): number | null {
  return time + refresh / 2 < deadline ? null : time + interval;
}

export function displayRefreshInterval(callbackGaps: readonly number[]): number | null {
  const gaps = callbackGaps.filter((gap) => gap > 2 && gap < 50).sort((a, b) => a - b);
  return gaps.length >= 8 ? gaps[gaps.length >> 1] : null;
}

// A whole number of display refreshes closest to 60 fps keeps GPU frames evenly spaced.
export function gpuFrameInterval(refresh: number | null): number {
  if (!refresh) return 1000 / 60;
  return Math.max(1, Math.round(1000 / 60 / refresh)) * refresh;
}

export function animationFrameInterval(
  previous: number,
  renderTime: number,
  preparationFrame = false,
  minimum = CANVAS_FRAME_INTERVAL,
): number {
  const target = Math.max(minimum, renderTime * 1.5);
  return preparationFrame
    ? CANVAS_FRAME_INTERVAL
    : target > previous ? target : Math.max(target, previous * 0.8);
}
