import { describe, expect, it } from 'vitest';
import { getTilingProofScope } from '../tiling-proof-scope';

describe('tiling proof scope', () => {
  it.each([
    ['square', 'square'],
    ['triangular', 'triangular'],
    ['hexagonal', 'hexagonal'],
    ['trihexagonal', 'trihexagonal'],
    ['elongated-triangular', 'elongatedTriangular'],
    ['snub-hexagonal', 'snubHexagonal'],
    ['truncated-hexagonal', 'truncatedHexagonal'],
    ['snub-square', 'snubSquare'],
    ['rhombitrihexagonal', 'rhombitrihexagonal'],
  ] as const)('links the exact %s plane-tiling proof', (id, spec) => {
    const scope = getTilingProofScope(id);

    expect(scope.exactModel.evidence).toContainEqual(
      expect.objectContaining({
        label: `Lean theorem: ${spec}_polygons_tile_plane`,
        path: 'TessellaProofs/Periodic/TilingsGeometry.lean',
        theorem: `${spec}_polygons_tile_plane`,
      })
    );
    expect(scope.exactModel.summary).toContain('cover the plane with pairwise-disjoint interiors');
    expect(scope.limitations).toContain('Float output');
  });

  it('does not extend the equilateral tiling proof to other triangular runtime choices', () => {
    expect(getTilingProofScope('triangular').limitations).toContain(
      'non-equilateral runtime choices'
    );
  });

  it('states the complete exact-model proof scope for 4.6.12', () => {
    const scope = getTilingProofScope('truncated-trihexagonal');
    const evidence = scope.exactModel.evidence.map(({ label }) => label);

    expect(evidence).toContain(
      'Lean theorem: truncatedTrihexagonal_polygons_tile_plane'
    );
    expect(evidence).toContain(
      'Lean theorem: truncatedTrihexagonal_vertex_incidence_in_window'
    );
    expect(evidence).toContain('Lean theorem: truncatedTrihexagonal_real_vertex_configuration');
    expect(scope.exactModel.summary).toContain('cover the plane');
    expect(scope.exactModel.summary).toContain('pairwise-disjoint interiors');
    expect(scope.limitations).toContain('exact 4.6.12 specification');
    expect(scope.limitations).toContain('runtime Float output');
  });

  it('states the exact parameter boundary for truncated-square results', () => {
    const scope = getTilingProofScope('truncated-square');

    expect(scope.exactModel.evidence.map(({ label }) => label)).toContain(
      'Lean theorem: truncatedSquare_polygons_tile_plane'
    );
    expect(scope.exactModel.evidence.map(({ label }) => label)).toContain(
      'Lean theorem: tilePolygons_tile_plane'
    );
    expect(scope.exactModel.evidence.map(({ label }) => label)).toContain(
      'Lean theorem: slider_tilePolygons_tile_plane'
    );
    expect(scope.exactModel.evidence.map(({ label }) => label)).not.toContain(
      'Lean theorem: slider_zero_tilePolygons_tile_plane'
    );
    expect(scope.exactModel.evidence.map(({ label }) => label)).toContain(
      'Lean theorem: slider_zero_squarePolygons_tile_plane'
    );
    expect(scope.exactModel.evidence.map(({ label }) => label)).toContain(
      'Lean theorem: closed_slider_tilePolygons_tile_plane'
    );
    expect(scope.exactModel.summary).toContain('every exact-real cut 0 < c < a/2');
    expect(scope.exactModel.summary).toContain('at zero cut');
    expect(scope.limitations).toContain('runtime Float implementation');
    expect(scope.limitations).toContain('c < 1e-9');
    expect(scope.limitations).toContain('vertex configuration');
  });

  it('keeps P1 proof scope distinct from P2 and P3 substitution results', () => {
    const p1 = getTilingProofScope('penrose', { penroseType: 'P1' });
    const p2 = getTilingProofScope('penrose', { penroseType: 'P2' });
    const p3 = getTilingProofScope('penrose');

    expect(p1.exactModel.summary).toContain('P1 outline edges');
    expect(p1.limitations).toContain('P1 substitution and patch validity are not proved');
    expect(p2.limitations).toContain('infinite aperiodicity');
    expect(p2.runtimeCorrespondence.evidence.map(({ label }) => label)).toEqual([
      'Lean theorem: penroseP2Checked_eq_renderPruned',
    ]);
    expect(p3.runtimeCorrespondence.evidence.map(({ label }) => label)).toEqual([
      'Lean theorem: penroseP3Checked_eq_renderPruned',
    ]);
  });

  it('distinguishes exact cut-and-project coverage from multigrid and Float output', () => {
    const window = getTilingProofScope('ammann-beenker');
    const multigrid = getTilingProofScope('ammann-beenker', { ammannConstruction: 'multigrid' });
    expect(window.exactModel.summary).toContain('every exact shift');
    expect(window.exactModel.summary).toContain('cover the plane with pairwise-disjoint interiors');
    expect(window.limitations).toContain('Float viewport-query completeness and Float output accuracy are not proved');
    expect(window.exactModel.evidence).toContainEqual(expect.objectContaining({
      label: 'Lean theorem: accepted_faces_polygons_tile_plane',
      path: 'TessellaProofs/AmmannBeenker/Polygon.lean',
      theorem: 'accepted_faces_polygons_tile_plane',
    }));
    expect(multigrid.limitations).toContain('Float grid selection');
    expect(multigrid.limitations).toContain('refuse small viewports');
    expect(multigrid.limitations).toContain('global coverage or non-overlap are not proved');
    expect(multigrid.exactModel.evidence.map(item => item.label)).not.toContain(
      'Lean theorem: accepted_faces_polygons_tile_plane'
    );
    expect(window.runtimeCorrespondence.status).toBe('proved');
    expect(multigrid.runtimeCorrespondence.status).toBe('partial');
  });

  it('surfaces exact-model, runtime-correspondence, and viewport assurance separately', () => {
    const periodic = getTilingProofScope('truncated-trihexagonal');
    expect(periodic.exactModel.status).toBe('proved');
    expect(periodic.runtimeCorrespondence.status).toBe('partial');
    expect(periodic.runtimeCorrespondence.evidence.map(({ label }) => label)).toContain(
      'Lean theorem: rejects_nonfinite_inputs'
    );
    expect(periodic.viewportVerified.status).toBe('open');
    expect(periodic.viewportVerified.summary).toContain('without gaps or overlaps');
    expect(periodic.viewportVerified.evidence).toHaveLength(0);
  });
});
