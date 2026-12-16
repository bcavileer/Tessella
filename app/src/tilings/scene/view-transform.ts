import type { Point } from '@/tilings/generate/polygon';
import type { RenderOptions, RotationCenter } from './state';

export function renderRotation(options: RenderOptions): number {
  return options.rotation + (options.motion?.rotate ? options.motion.rotationPhase * 360 : 0);
}

export function rotatePoint(point: Point, angle: number): Point {
  const cos = Math.cos(angle);
  const sin = Math.sin(angle);
  return { x: point.x * cos - point.y * sin, y: point.x * sin + point.y * cos };
}

export function effectivePan(options: RenderOptions): Point {
  const pan = { x: options.panX, y: options.panY };
  return options.rotationCenter === 'pattern'
    ? rotatePoint(pan, -renderRotation(options) * Math.PI / 180)
    : pan;
}

export function panForRotationCenter(options: RenderOptions, center: RotationCenter): Point {
  const pan = { x: options.panX, y: options.panY };
  if (center === options.rotationCenter) return pan;
  const angle = renderRotation(options) * Math.PI / 180;
  return rotatePoint(pan, center === 'pattern' ? angle : -angle);
}

export function panDeltaToScreen(delta: Point, options: RenderOptions): Point {
  const rotated = options.rotationCenter === 'view'
    ? rotatePoint(delta, renderRotation(options) * Math.PI / 180)
    : delta;
  return { x: rotated.x * options.zoomLevel, y: rotated.y * options.zoomLevel };
}
