import { initializeNativeCore } from '../lean-native';
import { generatePenrose, planPenroseSubdivision } from './penrose';
import { getTiling } from './index';
import { bbox, boundsIntersect } from './geometry';
import { adaptiveTileSize, AMMANN_MAX_LINES } from './detail';
import {
  decodeGeneratorBuffer,
  encodeGeneratorTiles,
  GeneratorBackend,
  P2GeneratorRequest,
  P3GeneratorRequest,
  PeriodicGeneratorRequest,
  PeriodicTiling,
} from './generator-boundary';

const periodicIds: Record<PeriodicTiling, number> = {
  square: 0,
  triangular: 1,
  hexagonal: 2,
  'truncated-square': 3,
  trihexagonal: 4,
  'elongated-triangular': 5,
  'snub-hexagonal': 6,
  'truncated-hexagonal': 7,
  'snub-square': 8,
  rhombitrihexagonal: 9,
};

function periodicVariant(request: PeriodicGeneratorRequest): number {
  if (request.tiling === 'triangular') {
    return request.params?.triangleType === 'isosceles' ? 1 :
      request.params?.triangleType === 'scalene' ? 2 : 0;
  }
  if (request.tiling === 'hexagonal') return request.params?.hexOrientation === 'flat' ? 1 : 0;
  if (request.tiling === 'snub-square' || request.tiling === 'snub-hexagonal') {
    return request.params?.snubChirality === 'left' ? 1 : 0;
  }
  return 0;
}

export const typescriptGeneratorBackend: GeneratorBackend = {
  id: 'typescript',
  label: 'TypeScript',
  available: () => true,
  async generate(request) {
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
        : (await getTiling(request.tiling).generate(
          request.bounds, request.tileSize,
          request.tiling === 'ammann-beenker' ? {} : request.params ?? {},
          request.tiling === 'ammann-beenker' ? request.detailBounds : undefined,
        ))
          .filter((tile) => boundsIntersect(bbox(tile.vertices), request.bounds));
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
    if (request.tiling === 'ammann-beenker') {
      const bounds = request.detailBounds ?? request.bounds;
      if (![bounds.minX, bounds.minY, bounds.maxX, bounds.maxY, request.tileSize].every(Number.isFinite) ||
          request.tileSize <= 0 || bounds.maxX < bounds.minX || bounds.maxY < bounds.minY) {
        throw new Error('The Ammann-Beenker detail bounds or tile size are invalid.');
      }
      const span = Math.max(bounds.maxX - bounds.minX, bounds.maxY - bounds.minY) / 2;
      const size = adaptiveTileSize(request.tileSize, span / AMMANN_MAX_LINES);
      const raw = core.ammannBeenker(
        request.bounds.minX, request.bounds.minY, request.bounds.maxX, request.bounds.maxY, size,
      );
      return encodeGeneratorTiles(request, decodeGeneratorBuffer(raw, request)
        .filter((tile) => boundsIntersect(bbox(tile.vertices), request.bounds)));
    }
    const values = core.periodic(
      periodicIds[request.tiling], periodicVariant(request), request.params?.truncationLevel ?? 1,
      request.bounds.minX, request.bounds.minY, request.bounds.maxX, request.bounds.maxY,
      request.tileSize,
    );
    const tiles = decodeGeneratorBuffer(values, request).filter((tile) => {
      const box = bbox(tile.vertices);
      if (request.tiling === 'square') {
        return box.maxX > request.bounds.minX && box.minX < request.bounds.maxX &&
          box.maxY > request.bounds.minY && box.minY < request.bounds.maxY;
      }
      return boundsIntersect(box, request.bounds);
    });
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
