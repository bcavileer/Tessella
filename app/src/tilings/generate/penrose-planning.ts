import { PatternParameters } from './types';
import { Point } from './polygon';
import { Bounds, expandBounds } from './polygon';

const PHI = (1 + Math.sqrt(5)) / 2;

export interface Tri {
  /** 0 = acute (thin half / kite half), 1 = gnomon (thick half / dart half). */
  type: 0 | 1;
  a: Point;
  b: Point;
  c: Point;
}

export interface PenroseSubdivisionPlan {
  initial: Tri[];
  steps: number;
  edge: number;
  radius: number;
  paddedBounds: Bounds;
  rotation: number;
}

export interface PenroseCoreRequest {
  plan: PenroseSubdivisionPlan;
  rotationSteps: number;
  unitBounds: Bounds;
}

/** Initial wheel of 10 acute half tiles around the origin. */
export function initialWheel(radius: number, variant: 'P2' | 'P3', rotation = 0): Tri[] {
  const tris: Tri[] = [];
  if (variant === 'P3') {
    // Thin-rhombus halves have their apex at the origin.
    for (let i = 0; i < 10; i++) {
      let b: Point = {
        x: radius * Math.cos(((2 * i - 1) * Math.PI) / 10 + rotation),
        y: radius * Math.sin(((2 * i - 1) * Math.PI) / 10 + rotation),
      };
      let c: Point = {
        x: radius * Math.cos(((2 * i + 1) * Math.PI) / 10 + rotation),
        y: radius * Math.sin(((2 * i + 1) * Math.PI) / 10 + rotation),
      };
      if (i % 2 === 0) [b, c] = [c, b];
      tris.push({ type: 0, a: { x: 0, y: 0 }, b, c });
    }
  } else {
    // P2 half tiles carry their apex as the second vertex.
    for (let k = 0; k < 5; k++) {
      const axis = (2 * Math.PI * k) / 5 + rotation;
      const b: Point = { x: radius * Math.cos(axis), y: radius * Math.sin(axis) };
      for (const sign of [-1, 1]) {
        const angle = axis + (sign * Math.PI) / 5;
        const c: Point = { x: radius * Math.cos(angle), y: radius * Math.sin(angle) };
        tris.push({ type: 0, a: b, b: { x: 0, y: 0 }, c });
      }
    }
  }
  return tris;
}

export function planPenroseSubdivision(
  bounds: Bounds,
  tileSize: number,
  params: PatternParameters,
  variant: 'P2' | 'P3',
  seedBounds?: Bounds,
): PenroseSubdivisionPlan {
  const detail = Math.round(params.iterations ?? 4);
  const edge = tileSize * Math.pow(PHI, 4 - detail);
  const paddedBounds = expandBounds(bounds, 3 * edge);
  // Wheels two levels apart nest after a 36-degree rotation.
  const seed = seedBounds ? expandBounds(seedBounds, 3 * edge) : paddedBounds;
  const coverRadius = Math.max(
    Math.hypot(paddedBounds.minX, paddedBounds.minY),
    Math.hypot(paddedBounds.maxX, paddedBounds.minY),
    Math.hypot(paddedBounds.minX, paddedBounds.maxY),
    Math.hypot(paddedBounds.maxX, paddedBounds.maxY),
    Math.hypot(seed.minX, seed.minY),
    Math.hypot(seed.maxX, seed.minY),
    Math.hypot(seed.minX, seed.maxY),
    Math.hypot(seed.maxX, seed.maxY),
  );
  let steps = Math.max(1, Math.ceil(Math.log(coverRadius / (0.9 * edge)) / Math.log(PHI)));
  if (steps % 2 === 0) steps++;
  const radius = edge * Math.pow(PHI, steps);
  const rotation = steps % 4 === 1 ? Math.PI / 5 : 0;
  return { initial: initialWheel(radius, variant, rotation), steps, edge, radius, paddedBounds, rotation };
}

export function planPenroseCoreRequest(
  bounds: Bounds,
  tileSize: number,
  params: PatternParameters,
  variant: 'P2' | 'P3',
  seedBounds?: Bounds,
): PenroseCoreRequest {
  const plan = planPenroseSubdivision(bounds, tileSize, params, variant, seedBounds);
  const rotationSteps = Math.round(plan.rotation / (Math.PI / 5));
  if (Math.abs(plan.rotation - rotationSteps * (Math.PI / 5)) > 1e-9) {
    throw new Error(`${variant} rotation ${plan.rotation} is not a whole number of 36 degree steps`);
  }
  return {
    plan,
    rotationSteps,
    unitBounds: {
      minX: plan.paddedBounds.minX / plan.radius,
      minY: plan.paddedBounds.minY / plan.radius,
      maxX: plan.paddedBounds.maxX / plan.radius,
      maxY: plan.paddedBounds.maxY / plan.radius,
    },
  };
}

export function p1SeedSteps(bounds: Bounds, edge: number): number {
  const radius = Math.max(
    Math.hypot(bounds.minX, bounds.minY), Math.hypot(bounds.maxX, bounds.minY),
    Math.hypot(bounds.minX, bounds.maxY), Math.hypot(bounds.maxX, bounds.maxY),
  );
  return Math.max(1, Math.ceil(Math.log(2.2 * radius / edge) / Math.log(PHI * PHI)));
}
