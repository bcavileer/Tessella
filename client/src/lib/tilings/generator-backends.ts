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

function rotate(point: Point, angle: number): Point {
  const cosine = Math.cos(angle);
  const sine = Math.sin(angle);
  return {
    x: point.x * cosine - point.y * sine,
    y: point.x * sine + point.y * cosine,
  };
}

function inverseRotatedBounds(bounds: P2GeneratorRequest['bounds'], angle: number) {
  const corners = [
    rotate({ x: bounds.minX, y: bounds.minY }, -angle),
    rotate({ x: bounds.maxX, y: bounds.minY }, -angle),
    rotate({ x: bounds.maxX, y: bounds.maxY }, -angle),
    rotate({ x: bounds.minX, y: bounds.maxY }, -angle),
  ];
  return {
    minX: Math.min(...corners.map((point) => point.x)),
    minY: Math.min(...corners.map((point) => point.y)),
    maxX: Math.max(...corners.map((point) => point.x)),
    maxY: Math.max(...corners.map((point) => point.y)),
  };
}

/**
 * What the compiled Lean P2 generator needs. It generates the exact wheel at
 * radius 1 and prunes against this box in that unit space; scale and rotation
 * apply only when it emits floats.
 */
function p2CoreCall(request: P2GeneratorRequest) {
  const plan = planPenroseSubdivision(
    request.bounds,
    request.tileSize,
    { penroseType: 'P2', iterations: request.detail },
    'P2',
  );
  const radius = plan.radius;
  const rotated = inverseRotatedBounds(plan.paddedBounds, plan.rotation);
  return {
    scale: radius,
    rotation: plan.rotation,
    depth: plan.steps,
    minX: rotated.minX / radius,
    minY: rotated.minY / radius,
    maxX: rotated.maxX / radius,
    maxY: rotated.maxY / radius,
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
        call.scale, call.rotation, call.depth, call.minX, call.minY, call.maxX, call.maxY,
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
