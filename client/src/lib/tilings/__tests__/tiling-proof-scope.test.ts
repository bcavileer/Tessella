import { describe, expect, it } from 'vitest';
import { getTilingProofScope } from '../../tiling-proof-scope';

describe('tiling proof scope', () => {
  it('associates periodic exact claims with Lean evidence and names unproved boundaries', () => {
    const scope = getTilingProofScope('hexagonal');

    expect(scope.evidence.map(({ label }) => label)).toContain(
      'Lean theorem: hexagonal_infinite_lattice_edge_partners'
    );
    expect(scope.summary).toContain('exact periodic specification');
    expect(scope.limitations).toContain('does not prove plane coverage');
    expect(scope.limitations).toContain('Float output');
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

    expect(scope.summary).toContain('0 < c < a/2');
    expect(scope.summary).toContain('at zero cut');
    expect(scope.limitations).toContain('do not prove coverage');
  });

  it('keeps P1 proof scope distinct from P2 and P3 substitution results', () => {
    const p1 = getTilingProofScope('penrose', { penroseType: 'P1' });
    const p2 = getTilingProofScope('penrose', { penroseType: 'P2' });

    expect(p1.summary).toContain('P1 outline edge lengths');
    expect(p1.limitations).toContain('P1 substitution and patch validity are not proved');
    expect(p2.summary).toContain('P2 and P3');
    expect(p2.limitations).toContain('infinite aperiodicity are not proved');
  });
});
