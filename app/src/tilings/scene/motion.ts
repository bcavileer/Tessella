import { ANIMATION_CYCLE_SECONDS, type AnimationPhases, type MotionSettings } from './state';

export function advanceAnimationPhases(phases: AnimationPhases, motion: MotionSettings, elapsedMs: number): AnimationPhases {
  const elapsed = elapsedMs / (ANIMATION_CYCLE_SECONDS * 1000);
  return {
    rotationPhase: (phases.rotationPhase + elapsed * motion.rotationSpeed) % 1,
    colorPhase: (phases.colorPhase + elapsed * motion.colorSpeed) % 1,
  };
}

export function formatRotationTime(speed: number): string {
  const totalSeconds = Math.round(ANIMATION_CYCLE_SECONDS / speed);
  const hours = Math.floor(totalSeconds / 3600);
  const minutes = Math.floor((totalSeconds % 3600) / 60);
  const seconds = totalSeconds % 60;
  return [
    hours ? `${hours}h` : '',
    minutes ? `${minutes}m` : '',
    seconds ? `${seconds}s` : '',
  ].filter(Boolean).join(' ');
}
