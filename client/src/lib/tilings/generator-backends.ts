import { initializeLeanGeometry } from '../lean-geometry';
import { decodeLeanTiles } from '../lean-geometry-buffer';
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

async function generateLeanP2(request: P2GeneratorRequest): Promise<Float64Array> {
  const program = await initializeLeanGeometry();
  const plan = planPenroseSubdivision(
    request.bounds,
    request.tileSize,
    { penroseType: 'P2', iterations: request.detail },
    'P2',
  );
  // Lean generates the exact wheel at radius 1 and prunes against this box in
  // that unit space; scale and rotation are applied when it emits floats.
  const radius = plan.radius;
  const rotated = inverseRotatedBounds(plan.paddedBounds, plan.rotation);
  const values = program.call(
    'TessellaWasm.Generator.penroseP2Pruned',
    radius,
    plan.rotation,
    plan.steps,
    rotated.minX / radius,
    rotated.minY / radius,
    rotated.maxX / radius,
    rotated.maxY / radius,
  );
  if (!Array.isArray(values)) {
    throw new Error('Lean geometry returned an invalid float buffer.');
  }
  const raw = decodeGeneratorBuffer(values, request)
    .filter((tile) => boundsIntersect(bbox(tile.vertices), request.bounds));
  return encodeGeneratorTiles(request, raw);
}

export const leanVirGeneratorBackend: GeneratorBackend = {
  id: 'lean-vir',
  label: 'Lean VIR',
  available: () => true,
  async generate(request) {
    if (request.tiling === 'penrose-p2') return generateLeanP2(request);
    const program = await initializeLeanGeometry();
    const values = program.call(
      'TessellaWasm.Generator.rhombitrihexagonal',
      request.bounds.minX,
      request.bounds.minY,
      request.bounds.maxX,
      request.bounds.maxY,
      request.tileSize,
    );
    const tiles = decodeLeanTiles(values)
      .filter((tile) => boundsIntersect(bbox(tile.vertices), request.bounds))
      .map((tile) => ({
        ...tile,
        colorIndex: tile.vertices.length === 6 ? 0 :
          tile.vertices.length === 4 ? 1 : 2,
      }));
    return encodeGeneratorTiles(request, tiles);
  },
};

export const nativeGeneratorBackend: GeneratorBackend = {
  id: 'native',
  label: 'Native compiled',
  available: () => false,
  generate() {
    throw new Error('Native compiled generator backend is not implemented.');
  },
};

export const availableGeneratorBackends = [
  typescriptGeneratorBackend,
  leanVirGeneratorBackend,
  nativeGeneratorBackend,
] as const;

export function backendFor(id: string): GeneratorBackend | undefined {
  return availableGeneratorBackends.find((backend) => backend.id === id);
}
