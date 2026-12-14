import { describe, expect, it } from 'vitest';
import { getTilingProofScope } from '../../tiling-proof-scope';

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

    expect(scope.evidence).toContainEqual(
      expect.objectContaining({
        label: `Lean theorem: ${spec}_polygons_tile_plane`,
        href: expect.stringMatching(/\/proofs\/TessellaProofs\/Periodic\/TilingsGeometry\.lean$/),
      })
    );
    expect(scope.summary).toContain('cover the plane with pairwise-disjoint interiors');
    expect(scope.limitations).toContain('Float output');
  });

  it('does not extend the equilateral tiling proof to other triangular runtime choices', () => {
    expect(getTilingProofScope('triangular').limitations).toContain(
      'non-equilateral runtime choices'
    );
  });

  it('states the complete exact-model proof scope for 4.6.12', () => {
    const scope = getTilingProofScope('truncated-trihexagonal');
    const evidence = scope.evidence.map(({ label }) => label);

    expect(evidence).toContain(
      'Lean theorem: truncatedTrihexagonal_polygons_tile_plane'
    );
    expect(evidence).toContain(
      'Lean theorem: truncatedTrihexagonal_vertex_incidence_in_window'
    );
    expect(scope.summary).toContain('cover the plane');
    expect(scope.summary).toContain('pairwise-disjoint interiors');
    expect(scope.limitations).toContain('exact 4.6.12 specification');
    expect(scope.limitations).toContain('runtime Float output');
  });

  it('states the exact parameter boundary for truncated-square results', () => {
    const scope = getTilingProofScope('truncated-square');

    expect(scope.evidence.map(({ label }) => label)).toContain(
      'Lean theorem: truncatedSquare_polygons_tile_plane'
    );
    expect(scope.evidence.map(({ label }) => label)).toContain(
      'Lean theorem: tilePolygons_tile_plane'
    );
    expect(scope.evidence.map(({ label }) => label)).toContain(
      'Lean theorem: slider_tilePolygons_tile_plane'
    );
    expect(scope.evidence.map(({ label }) => label)).not.toContain(
      'Lean theorem: slider_zero_tilePolygons_tile_plane'
    );
    expect(scope.evidence.map(({ label }) => label)).toContain(
      'Lean theorem: slider_zero_squarePolygons_tile_plane'
    );
    expect(scope.evidence.map(({ label }) => label)).toContain(
      'Lean theorem: closed_slider_tilePolygons_tile_plane'
    );
    expect(scope.summary).toContain('every exact-real cut 0 < c < a/2');
    expect(scope.summary).toContain('0 < c < a/2');
    expect(scope.summary).toContain('at zero cut');
    expect(scope.limitations).toContain('runtime Float implementation');
    expect(scope.limitations).toContain('c < 1e-9');
    expect(scope.limitations).toContain('vertex configuration');
  });

  it('keeps P1 proof scope distinct from P2 and P3 substitution results', () => {
    const p1 = getTilingProofScope('penrose', { penroseType: 'P1' });
    const p2 = getTilingProofScope('penrose', { penroseType: 'P2' });

    expect(p1.summary).toContain('P1 outline edge lengths');
    expect(p1.limitations).toContain('P1 substitution and patch validity are not proved');
    expect(p2.summary).toContain('P2 and P3');
    expect(p2.limitations).toContain('infinite aperiodicity are not proved');
  });

  it('distinguishes exact cut-and-project coverage from multigrid and Float output', () => {
    const window = getTilingProofScope('ammann-beenker');
    const multigrid = getTilingProofScope('ammann-beenker', { ammannConstruction: 'multigrid' });
    expect(window.summary).toContain('every exact shift');
    expect(window.summary).toContain('cover the plane with pairwise-disjoint interiors');
    expect(window.limitations).toContain('Float viewport-query completeness and Float output accuracy are not proved');
    expect(window.evidence).toContainEqual(expect.objectContaining({
      label: 'Lean theorem: accepted_faces_polygons_tile_plane',
      href: expect.stringMatching(/\/proofs\/TessellaProofs\/AmmannBeenker\/Polygon\.lean$/),
    }));
    expect(multigrid.limitations).toContain('Float grid selection');
    expect(multigrid.limitations).toContain('refuse small viewports');
    expect(multigrid.limitations).toContain('global coverage or non-overlap are not proved');
    expect(multigrid.evidence.map(item => item.label)).not.toContain(
      'Lean theorem: accepted_faces_polygons_tile_plane'
    );
  });
});
