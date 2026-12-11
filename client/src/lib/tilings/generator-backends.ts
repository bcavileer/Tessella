import { initializeNativeCore } from '../lean-native';
import { generatePenrose, planPenroseSubdivision } from './penrose';
import { generateRhombitrihexagonal } from './rhombitrihexagonal';
import { bbox, boundsIntersect } from './geometry';
import {
  decodeGeneratorBuffer,
  encodeGeneratorTiles,
  GeneratorBackend,
  P2GeneratorRequest,
} from './generator-boundary';
import { Point } from '@/types/tiling';

export const typescriptGeneratorBackend: GeneratorBackend = {
  id: 'typescript',
  label: 'TypeScript',
  available: () => true,
  generate(request) {
    const tiles = request.tiling === 'penrose-p2'
      ? generatePenrose(
        request.bounds,
        request.tileSize,
        { penroseType: 'P2', iterations: request.detail },
      )
      : generateRhombitrihexagonal(request.bounds, request.tileSize);
    return encodeGeneratorTiles(request, tiles);
  },
};

/**
 * What the compiled Lean P2 generator needs. It generates the exact wheel at
 * radius 1, rotates it exactly by `rotationSteps` steps of 36 degrees, and prunes
 * against the host-aligned padded box in that unit space; only `scale` applies
 * when it emits floats.
 */
function p2CoreCall(request: P2GeneratorRequest) {
  const plan = planPenroseSubdivision(
    request.bounds,
    request.tileSize,
    { penroseType: 'P2', iterations: request.detail },
    'P2',
  );
  const radius = plan.radius;
  const step = Math.PI / 5;
  const rotationSteps = Math.round(plan.rotation / step);
  if (Math.abs(plan.rotation - rotationSteps * step) > 1e-9) {
    throw new Error(`P2 rotation ${plan.rotation} is not a whole number of 36 degree steps`);
  }
  const box = plan.paddedBounds;
  return {
    scale: radius,
    rotationSteps,
    depth: plan.steps,
    minX: box.minX / radius,
    minY: box.minY / radius,
    maxX: box.maxX / radius,
    maxY: box.maxY / radius,
  };
}

function finishP2(request: P2GeneratorRequest, values: ArrayLike<number>): Float64Array {
  const raw = decodeGeneratorBuffer(values, request)
    .filter((tile) => boundsIntersect(bbox(tile.vertices), request.bounds));
  return encodeGeneratorTiles(request, raw);
}

export const nativeGeneratorBackend: GeneratorBackend = {
  id: 'native',
  label: 'Native compiled (WebAssembly)',
  async available() {
    try {
      await initializeNativeCore();
      return true;
    } catch {
      return false;
    }
  },
  async generate(request) {
    const core = await initializeNativeCore();
    if (request.tiling === 'penrose-p2') {
      const call = p2CoreCall(request);
      return finishP2(request, core.penroseP2(
        call.scale, call.rotationSteps, call.depth, call.minX, call.minY, call.maxX, call.maxY,
      ));
    }
    const values = core.rhombitrihexagonal(
      request.bounds.minX, request.bounds.minY, request.bounds.maxX, request.bounds.maxY,
      request.tileSize,
    );
    const tiles = decodeGeneratorBuffer(values, request)
      .filter((tile) => boundsIntersect(bbox(tile.vertices), request.bounds));
    return encodeGeneratorTiles(request, tiles);
  },
};

export const availableGeneratorBackends = [
  typescriptGeneratorBackend,
  nativeGeneratorBackend,
] as const;

export function backendFor(id: string): GeneratorBackend | undefined {
  return availableGeneratorBackends.find((backend) => backend.id === id);
}
