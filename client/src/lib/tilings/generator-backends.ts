import { initializeNativeCore } from '../lean-native';
import { p1SeedSteps, planPenroseCoreRequest } from './penrose-planning';
import { adaptiveTileSize, AMMANN_MAX_LINES, PENROSE_TILE_BUDGET } from './detail';
import { PatternParameters } from '@/types/tiling';
import {
  filterGeneratorBuffer,
  P2GeneratorRequest,
  P3GeneratorRequest,
  PeriodicTiling,
  GeneratorRequest,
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
  'truncated-trihexagonal': 10,
};

export function periodicVariant(tiling: PeriodicTiling, params?: PatternParameters): number {
  if (tiling === 'triangular') {
    return params?.triangleType === 'isosceles' ? 1 :
      params?.triangleType === 'scalene' ? 2 : 0;
  }
  if (tiling === 'hexagonal') return params?.hexOrientation === 'flat' ? 1 : 0;
  if (tiling === 'snub-square' || tiling === 'snub-hexagonal') {
    return params?.snubChirality === 'left' ? 1 : 0;
  }
  return 0;
}

/**
 * What the compiled Lean P2/P3 generators need. They generate the exact wheel
 * at radius 1, rotate it exactly by `rotationSteps` steps of 36 degrees, and
 * prune against the host-aligned padded box in that unit space; only `scale`
 * applies when they emit floats.
 */
function penroseCoreCall(request: P2GeneratorRequest | P3GeneratorRequest) {
  const variant = request.tiling === 'penrose-p2' ? 'P2' : 'P3';
  return planPenroseCoreRequest(
    request.bounds,
    request.tileSize,
    { penroseType: variant, iterations: request.detail },
    variant,
    request.seedBounds,
  );
}

export const nativeGeneratorBackend = {
  async generate(request: GeneratorRequest): Promise<Float64Array> {
    const core = await initializeNativeCore();
    if (request.tiling === 'penrose-p1') {
      const { bounds } = request;
      const area = request.detailArea ?? (bounds.maxX - bounds.minX) * (bounds.maxY - bounds.minY);
      if (![bounds.minX, bounds.minY, bounds.maxX, bounds.maxY, request.tileSize,
        request.detail, area].every(Number.isFinite) || request.tileSize <= 0 || area < 0 ||
        bounds.maxX < bounds.minX || bounds.maxY < bounds.minY) {
        throw new Error('The Penrose P1 request is invalid.');
      }
      const phi = (1 + Math.sqrt(5)) / 2;
      const edge = adaptiveTileSize(
        request.tileSize * phi ** (4 - Math.round(request.detail)),
        Math.sqrt(area / PENROSE_TILE_BUDGET),
      );
      const depth = p1SeedSteps(bounds, edge);
      const raw = core.penroseP1(edge, depth, bounds.minX, bounds.minY, bounds.maxX, bounds.maxY);
      return filterGeneratorBuffer(raw, request);
    }
    if (request.tiling === 'penrose-p2' || request.tiling === 'penrose-p3') {
      const { plan, rotationSteps, unitBounds } = penroseCoreCall(request);
      const raw = request.tiling === 'penrose-p2'
        ? core.penroseP2(
          plan.radius, rotationSteps, plan.steps,
          unitBounds.minX, unitBounds.minY, unitBounds.maxX, unitBounds.maxY,
        )
        : core.penroseP3(
          plan.radius, rotationSteps, plan.steps,
          unitBounds.minX, unitBounds.minY, unitBounds.maxX, unitBounds.maxY,
        );
      return filterGeneratorBuffer(raw, request);
    }
    if (request.tiling === 'ammann-beenker') {
      const bounds = request.detailBounds ?? request.bounds;
      if (![bounds.minX, bounds.minY, bounds.maxX, bounds.maxY, request.tileSize].every(Number.isFinite) ||
          request.tileSize <= 0 || bounds.maxX < bounds.minX || bounds.maxY < bounds.minY) {
        throw new Error('The Ammann-Beenker detail bounds or tile size are invalid.');
      }
      const span = Math.max(bounds.maxX - bounds.minX, bounds.maxY - bounds.minY) / 2;
      const size = adaptiveTileSize(request.tileSize, span / AMMANN_MAX_LINES);
      const construction = request.params?.ammannConstruction ?? 'cut-and-project';
      const x = request.params?.phasonX ?? 0;
      const y = request.params?.phasonY ?? 0;
      if (!['cut-and-project', 'multigrid'].includes(construction) ||
          !Number.isInteger(x) || !Number.isInteger(y) ||
          Math.abs(x) > 10000 || Math.abs(y) > 10000 || x % 100 !== 0 || y % 100 !== 0) {
        throw new Error('The Ammann-Beenker construction or phason shift is invalid.');
      }
      const { minX, minY, maxX, maxY } = request.bounds;
      const raw = construction === 'multigrid'
        ? core.ammannBeenker(minX, minY, maxX, maxY, size)
        : core.ammannBeenkerWindow(minX, minY, maxX, maxY, size, 1801 + x, 2204, 3403 + y, 2602);
      return filterGeneratorBuffer(raw, request);
    }
    const values = core.periodic(
      periodicIds[request.tiling], periodicVariant(request.tiling, request.params), request.params?.truncationLevel ?? 1,
      request.bounds.minX, request.bounds.minY, request.bounds.maxX, request.bounds.maxY,
      request.tileSize,
    );
    return filterGeneratorBuffer(values, request);
  },
};
