import { describe, expect, it } from 'vitest';
import { inspectTiling } from '../inspection';
import { TILING_REGISTRY } from '../index';

const BOUNDS = { minX: -200, minY: -160, maxX: 200, maxY: 160 };


describe('tiling inspection', () => {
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
    expect(report.summary.vertexConfigurations).toContainEqual({
      configuration: '3-3-3-3-6',
      count: expect.any(Number),
    });
    expect(report.summary.angleSumFailureCount).toBe(0);
    expect(report.summary.unmatchedInteriorEdgeCount).toBe(0);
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
