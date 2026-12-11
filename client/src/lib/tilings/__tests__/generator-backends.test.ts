import { describe, expect, it } from 'vitest';
import { useLeanNodeHost } from '@/lib/lean-geometry-node';
import { Point, Tile } from '@/types/tiling';
import { bbox, boundsIntersect } from '../geometry';
import {
  decodeGeneratorBuffer,
  GeneratorBackend,
  GeneratorRequest,
  generateWithBackend,
} from '../generator-boundary';
import {
  leanVirGeneratorBackend,
  nativeGeneratorBackend,
  typescriptGeneratorBackend,
} from '../generator-backends';
import { planPenroseSubdivision } from '../penrose';
import { checkCoverage, checkEdgeToEdge } from './helpers';

const REQUESTS: GeneratorRequest[] = [
  {
    tiling: 'penrose-p2',
    bounds: { minX: -120, minY: -90, maxX: 120, maxY: 90 },
    tileSize: 40,
    detail: 2,
  },
  {
    tiling: 'rhombitrihexagonal',
    bounds: { minX: -160, minY: -120, maxX: 160, maxY: 120 },
    tileSize: 30,
  },
];

function vertexDistance(left: Point, right: Point): number {
  return Math.hypot(left.x - right.x, left.y - right.y);
}

function orientedError(left: Tile, right: Tile): number {
  if (left.vertices.length !== right.vertices.length) return Infinity;
  let minimum = Infinity;
  for (let reverse = 0; reverse < 2; reverse++) {
    const ordered = reverse === 0
      ? right.vertices
      : [...right.vertices].reverse();
    for (let start = 0; start < ordered.length; start++) {
      let maximum = 0;
      for (let index = 0; index < ordered.length; index++) {
        maximum = Math.max(
          maximum,
          vertexDistance(left.vertices[index], ordered[(start + index) % ordered.length]),
        );
      }
      minimum = Math.min(minimum, maximum);
    }
  }
  return minimum;
}

function compareMultiset(
  actual: Tile[],
  expected: Tile[],
  tolerance: number,
): number {
  expect(actual).toHaveLength(expected.length);
  const unmatched = [...expected];
  let maximum = 0;
  for (const tile of actual) {
    let bestIndex = -1;
    let bestError = Infinity;
    for (let index = 0; index < unmatched.length; index++) {
      if (tile.colorIndex !== unmatched[index].colorIndex) continue;
      const error = orientedError(tile, unmatched[index]);
      if (error < bestError) {
        bestError = error;
        bestIndex = index;
      }
    }
    maximum = Math.max(maximum, bestError);
    expect(bestError, `${tile.colorIndex}: ${tile.vertices.length}`).toBeLessThanOrEqual(tolerance);
    if (bestIndex >= 0) unmatched.splice(bestIndex, 1);
  }
  expect(unmatched).toHaveLength(0);
  return maximum;
}

const backends = [
  typescriptGeneratorBackend,
  leanVirGeneratorBackend,
] as const;

useLeanNodeHost();

describe.each(REQUESTS)('$tiling backend conformance', (request) => {
  it.each(backends)('$label counts, kinds, multiset, edges and coverage', async (backend) => {
    const reference = await typescriptGeneratorBackend.generate(request);
    const expected = decodeGeneratorBuffer(reference, request);
    const result = await backend.generate(request);
    const actual = decodeGeneratorBuffer(result, request);
    const isP2 = request.tiling === 'penrose-p2';
    // P2 coordinates scale with the wheel radius, so allow a relative error.
    const patchRadius = isP2
      ? planPenroseSubdivision(
        request.bounds,
        request.tileSize,
        { penroseType: 'P2', iterations: request.detail },
        'P2',
      ).radius
      : 1;
    const tolerance = 1e-9 * Math.max(1, patchRadius);

    expect(actual.map((tile) => tile.vertices.length).sort())
      .toEqual(expected.map((tile) => tile.vertices.length).sort());
    expect(actual.map((tile) => tile.colorIndex).sort())
      .toEqual(expected.map((tile) => tile.colorIndex).sort());
    compareMultiset(actual, expected, tolerance);

    const core = {
      minX: request.bounds.minX * 0.5,
      minY: request.bounds.minY * 0.5,
      maxX: request.bounds.maxX * 0.5,
      maxY: request.bounds.maxY * 0.5,
    };
    const edgeEpsilon = isP2 ? 1e-4 : 1e-8;
    expect(checkEdgeToEdge(actual, core, edgeEpsilon).mismatched).toEqual([]);
    const coverage = checkCoverage(actual, core, 256, isP2 ? 1e-3 : 1e-8);
    expect(coverage.gaps).toEqual([]);
    expect(coverage.overlaps).toEqual([]);
    expect(actual.every((tile) => boundsIntersect(bbox(tile.vertices), request.bounds))).toBe(true);
  });
});

it.each(['unavailable', 'throws'] as const)(
  'falls back to TypeScript when a preferred backend is %s',
  async (mode) => {
  const request = REQUESTS[0];
  const failingBackend: GeneratorBackend = {
    id: 'lean-vir',
    label: `${mode} Lean VIR`,
    available: () => mode === 'throws',
    generate: () => { throw new Error('load failed'); },
  };
  const result = await generateWithBackend(
    request,
    failingBackend,
    typescriptGeneratorBackend,
  );
  expect(result.backend.id).toBe('typescript');
  expect(result.backend.fallbackReason).toMatch(/unavailable|load failed/);
  expect(result.tiles.length).toBeGreaterThan(0);
  },
);

it('keeps the native backend explicitly unavailable', async () => {
  expect(await nativeGeneratorBackend.available()).toBe(false);
  expect(() => nativeGeneratorBackend.generate(REQUESTS[0])).toThrow(/not implemented/);
});
