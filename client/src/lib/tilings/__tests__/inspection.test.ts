import { describe, expect, it } from 'vitest';
import { analyzeDeterministicGeometry, inspectTiling } from '../inspection';
import type { Tile } from '@/types/tiling';
import { TILING_REGISTRY } from '../index';

const BOUNDS = { minX: -200, minY: -160, maxX: 200, maxY: 160 };

function tile(vertices: [number, number][]): Tile {
  return {
    vertices: vertices.map(([x, y]) => ({ x, y })),
    center: {
      x: vertices.reduce((sum, [x]) => sum + x, 0) / vertices.length,
      y: vertices.reduce((sum, [, y]) => sum + y, 0) / vertices.length,
    },
  };
}

describe('tiling inspection', () => {
  it('counts disconnected disks and annuli', () => {
    const square = (x: number, y: number) => tile([[x, y], [x + 1, y], [x + 1, y + 1], [x, y + 1]]);
    const core = { minX: -1, minY: -1, maxX: 10, maxY: 4 };
    const disks = analyzeDeterministicGeometry([square(0, 0), square(5, 0)], core, 1e-6);
    expect(disks).toMatchObject({ connectedComponents: 2, eulerCharacteristic: 2, holes: 0 });
    const ring: Tile[] = [];
    for (let x = 0; x < 3; x++) for (let y = 0; y < 3; y++) {
      if (x !== 1 || y !== 1) ring.push(square(x, y), square(x + 5, y));
    }
    expect(analyzeDeterministicGeometry(ring, core, 1e-6))
      .toMatchObject({ connectedComponents: 2, eulerCharacteristic: 0, holes: 2 });
  });

  it('retains both components when clipping splits a concave tile', () => {
    const u = tile([[0, 0], [4, 0], [4, 4], [3, 4], [3, 1], [1, 1], [1, 4], [0, 4]]);
    const result = analyzeDeterministicGeometry([u], { minX: 0, minY: 1, maxX: 4, maxY: 3 }, 1e-6);
    expect(result.areaMeasured).toBeCloseTo(4, 12);
    expect(result).toMatchObject({ connectedComponents: 2, eulerCharacteristic: 2, holes: 0 });
  });

  it('does not drop T-junction candidates in crowded cells', () => {
    const filler = tile([[0, 0.2], [2, 0.2], [2, 2.2], [0, 2.2]]);
    const crowded = Array.from({ length: 22 }, () => filler);
    const target = tile([[0, 0], [2, 0], [2, -2], [0, -2]]);
    const junction = tile([[1, 0], [0.9, -0.3], [1.1, -0.3]]);
    const core = { minX: -1, minY: -3, maxX: 3, maxY: 3 };
    const first = analyzeDeterministicGeometry([target, junction, ...crowded], core, 1e-6);
    const last = analyzeDeterministicGeometry([...crowded, target, junction], core, 1e-6);
    expect(last.tJunctionCount).toBeGreaterThan(0);
    expect(last.tJunctionCount).toBe(first.tJunctionCount);
  });

  it.each(['P1', 'P2', 'P3'] as const)('has disk topology for a %s patch', async (penroseType) => {
    const report = await inspectTiling('penrose', BOUNDS, 40, { penroseType, iterations: 4 }, 64);
    expect(report.summary.deterministic).toMatchObject({
      connectedComponents: 1, eulerCharacteristic: 1, holes: 0,
      orientedEdgeMismatchCount: 0, tJunctionCount: 0,
    });
    expect(report.diagnostics.status).toBe('no-issues-detected');
  });

  it('detects same-side duplicate edge incidence', () => {
    const result = analyzeDeterministicGeometry([
      tile([[0, 0], [1, 0], [1, 1], [0, 1]]),
      tile([[0, 0], [1, 0], [1, 1], [0, 1]]),
    ], { minX: -1, minY: -1, maxX: 3, maxY: 2 }, 1e-6);

    expect(result.orientedEdgeMismatchCount).toBeGreaterThan(0);
  });

  it('normalizes winding without flagging valid adjacent tiles', () => {
    const result = analyzeDeterministicGeometry([
      tile([[0, 0], [1, 0], [1, 1], [0, 1]]),
      tile([[1, 0], [1, 1], [2, 1], [2, 0]]),
    ], { minX: 0.1, minY: 0.1, maxX: 1.9, maxY: 0.9 }, 1e-6);
    expect(result).toMatchObject({
      orientedEdgeMismatchCount: 0, tJunctionCount: 0,
      eulerCharacteristic: 1, connectedComponents: 1, holes: 0,
    });
    expect(result.areaResidual).toBeCloseTo(0, 12);
  });

  it('detects a vertex landing in the interior of another edge', () => {
    const result = analyzeDeterministicGeometry([
      tile([[0, 0], [2, 0], [2, 2], [0, 2]]),
      tile([[1, 0], [1.5, -1], [2, 0]]),
    ], { minX: -1, minY: -1, maxX: 3, maxY: 3 }, 1e-6);

    expect(result.tJunctionCount).toBeGreaterThan(0);
  });

  it('reports deterministic geometry and sampled checks for a square patch', async () => {
    const first = await inspectTiling('square', BOUNDS, 40, {}, 128);
    const second = await inspectTiling('square', BOUNDS, 40, {}, 128);

    expect(first).toEqual(second);
    expect(first.schemaVersion).toBe(1);
    expect(first.tiling).toMatchObject({ id: 'square', periodic: true });
    expect(first.summary.tileCount).toBeGreaterThan(0);
    expect(first.summary.polygonCounts).toEqual({ '4': first.summary.tileCount });
    expect(first.summary.degenerateTileCount).toBe(0);
    expect(first.summary.sharedEdgeCount).toBeGreaterThan(0);
    expect(first.summary.unmatchedInteriorEdgeCount).toBe(0);
    expect(first.summary.vertexConfigurations).toContainEqual({
      configuration: '4-4-4-4',
      count: expect.any(Number),
    });
    expect(first.coverage).toMatchObject({
      method: 'deterministic-sampling',
      requestedSamples: 128,
      sampled: 128,
      gapSampleCount: 0,
      overlapSampleCount: 0,
    });
    expect(first.diagnostics.status).toBe('no-issues-detected');
    expect(first.limitations.join(' ')).toContain('not a proof');
  });

  it('rejects invalid bounds, tile sizes, and sample budgets', async () => {
    await expect(inspectTiling('square', BOUNDS, 0)).rejects.toThrow(/positive finite/);
    await expect(inspectTiling('square', { ...BOUNDS, maxX: -200 }, 40)).rejects.toThrow(/positive width/);
    await expect(inspectTiling('square', BOUNDS, 40, {}, 1_001)).rejects.toThrow(/Sample count/);
    await expect(inspectTiling('penrose', BOUNDS, 40, { iterations: 8 })).rejects.toThrow(/iterations/);
    await expect(inspectTiling('square', BOUNDS, 1, {}, 128)).rejects.toThrow(/geometry budget/);
  });

  it('does not call an undersized patch clean when it has no interior vertices', async () => {
    const report = await inspectTiling(
      'square',
      { minX: 1, minY: 1, maxX: 11, maxY: 11 },
      40,
      {},
      32
    );
    expect(report.diagnostics.status).toBe('inconclusive');
  });

  it('can inspect every registered generator with its default parameters', async () => {
    for (const entry of TILING_REGISTRY) {
      const report = await inspectTiling(entry.id, BOUNDS, 40, {}, 32);
      expect(report.summary.tileCount, entry.id).toBeGreaterThan(0);
      expect(report.coverage.requestedSamples, entry.id).toBe(32);
      expect(JSON.stringify(report), entry.id).not.toContain('null');
      expect(report.summary.deterministic, entry.id).toMatchObject({
        connectedComponents: 1, eulerCharacteristic: 1, holes: 0,
        orientedEdgeMismatchCount: 0, tJunctionCount: 0, vertexClusteringReliable: true,
      });
      expect(Math.abs(report.summary.deterministic.areaResidual), entry.id).toBeLessThan(1e-6);
    }
  });

  it('reports the P1 polygon types without claiming matching-rule proof', async () => {
    const report = await inspectTiling(
      'penrose',
      BOUNDS,
      40,
      { penroseType: 'P1', iterations: 4 },
      64
    );

    expect(Number(report.summary.polygonCounts['5'])).toBeGreaterThan(0);
    expect(Number(report.summary.polygonCounts['10'])).toBeGreaterThan(0);
    expect(report.summary.degenerateTileCount).toBe(0);
    expect(report.summary.angleSumFailureCount).toBe(0);
    expect(report.limitations.join(' ')).toContain('matching rules');
  });

  it('identifies the snub-hexagonal vertex configuration', async () => {
    const report = await inspectTiling('snub-hexagonal', BOUNDS, 40, { snubChirality: 'right' }, 64);
    expect(report.request.parameters).toEqual({ snubChirality: 'right' });
    expect(report.summary.vertexConfigurations).toContainEqual({
      configuration: '3-3-3-3-6',
      count: expect.any(Number),
    });
    expect(report.summary.angleSumFailureCount).toBe(0);
    expect(report.summary.unmatchedInteriorEdgeCount).toBe(0);
  });

  it('reports only the parameters the tiling uses', async () => {
    const report = await inspectTiling('snub-square', BOUNDS, 40, { snubChirality: 'left', triangleType: 'scalene' }, 16);
    expect(report.request.parameters).toEqual({});
  });

  it('identifies the elongated-triangular vertex configuration', async () => {
    const report = await inspectTiling('elongated-triangular', BOUNDS, 40, {}, 64);
    expect(report.summary.vertexConfigurations).toContainEqual({
      configuration: '3-3-3-4-4',
      count: expect.any(Number),
    });
    expect(report.summary.angleSumFailureCount).toBe(0);
    expect(report.summary.unmatchedInteriorEdgeCount).toBe(0);
  });

  it('identifies the exact rhombitrihexagonal vertex configuration', async () => {
    const report = await inspectTiling('rhombitrihexagonal', BOUNDS, 40, {}, 64);
    expect(report.summary.vertexConfigurations).toContainEqual({
      configuration: '3-4-6-4',
      count: expect.any(Number),
    });
    expect(report.summary.angleSumFailureCount).toBe(0);
    expect(report.summary.unmatchedInteriorEdgeCount).toBe(0);
  });

  it('identifies the truncated-trihexagonal 4.6.12 configuration', async () => {
    const report = await inspectTiling('truncated-trihexagonal', BOUNDS, 40, {}, 64);
    const configurations = report.summary.vertexConfigurations.map(({ configuration }) => configuration);
    expect(configurations).toContain('12-4-6');
    expect(configurations).toContain('12-6-4');
    expect(Number(report.summary.polygonCounts['4'])).toBeGreaterThan(0);
    expect(Number(report.summary.polygonCounts['6'])).toBeGreaterThan(0);
    expect(Number(report.summary.polygonCounts['12'])).toBeGreaterThan(0);
    expect(report.summary.angleSumFailureCount).toBe(0);
    expect(report.summary.unmatchedInteriorEdgeCount).toBe(0);
    expect(report.coverage.gapSampleCount).toBe(0);
    expect(report.coverage.overlapSampleCount).toBe(0);
  });
});
