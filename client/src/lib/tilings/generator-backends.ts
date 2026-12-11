import { initializeNativeCore } from '../lean-native';
import { generatePenrose, planPenroseSubdivision } from './penrose';
import { generateRhombitrihexagonal } from './rhombitrihexagonal';
import { bbox, boundsIntersect } from './geometry';
import {
  decodeGeneratorBuffer,
  encodeGeneratorTiles,
  GeneratorBackend,
  P2GeneratorRequest,
  P3GeneratorRequest,
} from './generator-boundary';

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
      : request.tiling === 'penrose-p3'
        ? generatePenrose(
          request.bounds,
          request.tileSize,
          { penroseType: 'P3', iterations: request.detail },
        )
        : generateRhombitrihexagonal(request.bounds, request.tileSize);
    return encodeGeneratorTiles(request, tiles);
  },
};

/**
 * What the compiled Lean P2/P3 generators need. They generate the exact wheel
 * at radius 1, rotate it exactly by `rotationSteps` steps of 36 degrees, and
 * prune against the host-aligned padded box in that unit space; only `scale`
 * applies when they emit floats.
 */
function penroseCoreCall(request: P2GeneratorRequest | P3GeneratorRequest) {
  const variant = request.tiling === 'penrose-p2' ? 'P2' : 'P3';
  const plan = planPenroseSubdivision(
    request.bounds,
    request.tileSize,
    { penroseType: variant, iterations: request.detail },
    variant,
  );
  const radius = plan.radius;
  const step = Math.PI / 5;
  const rotationSteps = Math.round(plan.rotation / step);
  if (Math.abs(plan.rotation - rotationSteps * step) > 1e-9) {
    throw new Error(`${variant} rotation ${plan.rotation} is not a whole number of 36 degree steps`);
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

function finishPenrose(
  request: P2GeneratorRequest | P3GeneratorRequest,
  values: ArrayLike<number>,
): Float64Array {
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
    if (request.tiling === 'penrose-p2' || request.tiling === 'penrose-p3') {
      const call = penroseCoreCall(request);
      const raw = request.tiling === 'penrose-p2'
        ? core.penroseP2(
          call.scale, call.rotationSteps, call.depth, call.minX, call.minY, call.maxX, call.maxY,
        )
        : core.penroseP3(
          call.scale, call.rotationSteps, call.depth, call.minX, call.minY, call.maxX, call.maxY,
        );
      return finishPenrose(request, raw);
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
