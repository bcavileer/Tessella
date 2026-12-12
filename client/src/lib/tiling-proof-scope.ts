import { PatternParameters, TilingType } from '@/types/tiling';

export interface TilingProofEvidence {
  label: string;
  href: string;
}

export interface TilingProofScope {
  summary: string;
  evidence: TilingProofEvidence[];
  limitations: string;
}

const REPOSITORY = 'https://github.com/bcavileer/Tessella/blob/main';

function source(path: string): string {
  return `${REPOSITORY}/${path}`;
}

function theorem(label: string, path: string): TilingProofEvidence {
  return { label: `Lean theorem: ${label}`, href: source(path) };
}

function periodicScope(
  regularity: string,
  edgePartners: string,
  path: string,
  applicability = 'These results concern the named exact cell, not every runtime option or its Float output.'
): TilingProofScope {
  return {
    summary: 'For the exact periodic specification, Lean proves regular tile geometry and distinct reversed-edge partners throughout the infinite lattice.',
    evidence: [theorem(regularity, path), theorem(edgePartners, path)],
    limitations: `This does not prove plane coverage, disjoint interiors, or the vertex configuration. ${applicability}`,
  };
}

const proofScopes: Record<TilingType, TilingProofScope> = {
  square: periodicScope(
    'square_cell_regular',
    'square_infinite_lattice_edge_partners',
    'proofs/TessellaExact/PeriodicTilings.lean'
  ),
  triangular: periodicScope(
    'triangular_cell_regular',
    'triangular_infinite_lattice_edge_partners',
    'proofs/TessellaExact/PeriodicTilings.lean',
    'The specification is equilateral; the non-equilateral runtime choices are not covered by these theorems.'
  ),
  hexagonal: periodicScope(
    'hexagonal_cell_regular',
    'hexagonal_infinite_lattice_edge_partners',
    'proofs/TessellaExact/PeriodicTilings.lean'
  ),
  'truncated-square': {
    summary: 'For a positive cell size and a nonzero cut with 0 < c < a/2, Lean proves strict turns and positive area in the exact parameterized model. It also proves edge partners; at zero cut, the collapsed vertices correspond to the square branch.',
    evidence: [
      theorem('strict_turns', 'proofs/TessellaComplex/TruncatedSquare.lean'),
      theorem('signedArea2_pos', 'proofs/TessellaComplex/TruncatedSquare.lean'),
      theorem('infinite_edge_partners', 'proofs/TessellaComplex/TruncatedSquare.lean'),
      theorem('zero_cut_octagon', 'proofs/TessellaComplex/TruncatedSquare.lean'),
    ],
    limitations: 'These facts do not prove coverage, disjoint interiors, or equivalence to the runtime Float implementation.',
  },
  trihexagonal: periodicScope(
    'trihexagonal_cell_regular',
    'trihexagonal_infinite_lattice_edge_partners',
    'proofs/TessellaExact/PeriodicTilings.lean'
  ),
  'elongated-triangular': periodicScope(
    'elongatedTriangular_cell_regular',
    'elongatedTriangular_infinite_lattice_edge_partners',
    'proofs/TessellaExact/PeriodicTilings.lean'
  ),
  'snub-hexagonal': periodicScope(
    'snubHexagonal_cell_regular',
    'snubHexagonal_infinite_lattice_edge_partners',
    'proofs/TessellaExact/PeriodicTilings.lean'
  ),
  'truncated-hexagonal': periodicScope(
    'truncatedHexagonal_cell_regular',
    'truncatedHexagonal_infinite_lattice_edge_partners',
    'proofs/TessellaExact/PeriodicTilings.lean'
  ),
  'snub-square': periodicScope(
    'snubSquare_cell_regular',
    'snubSquare_infinite_lattice_edge_partners',
    'proofs/TessellaExact/PeriodicTilings.lean'
  ),
  rhombitrihexagonal: periodicScope(
    'rhombitrihexagonal_cell_regular',
    'rhombitrihexagonal_infinite_lattice_edge_partners',
    'proofs/TessellaExact/Rhombitrihexagonal.lean'
  ),
  'truncated-trihexagonal': {
    summary: 'For the exact 4.6.12 periodic model, Lean proves that the convex hulls of its six vertex polygons cover the plane with pairwise-disjoint interiors. It also proves regular geometry, edge partners, and square-hexagon-dodecagon incidence at every base-cell vertex.',
    evidence: [
      theorem('truncatedTrihexagonal_polygons_tile_plane', 'proofs/TessellaComplex/PeriodicTilingsGeometry.lean'),
      theorem('truncatedTrihexagonal_tiles_plane', 'proofs/TessellaComplex/PeriodicTilingsGeometry.lean'),
      theorem('truncatedTrihexagonal_vertex_incidence_in_window', 'proofs/TessellaExact/PeriodicTilings.lean'),
      theorem('truncatedTrihexagonal_infinite_lattice_edge_partners', 'proofs/TessellaExact/PeriodicTilings.lean'),
    ],
    limitations: 'These results apply to the named exact 4.6.12 specification; equivalence to runtime Float output and other periodic specifications are not proved.',
  },
  penrose: {
    summary: 'Lean proves finite substitution-level coverage and disjointness for the exact P2 and P3 models. These are mathematical-model results, not a proof of all rendered patches.',
    evidence: [
      theorem('p2_finite_levels_disjoint', 'proofs/TessellaProofs/Coverage.lean'),
      theorem('p3_finite_levels_disjoint', 'proofs/TessellaProofs/Coverage.lean'),
      {
        label: 'Proof status and hypotheses',
        href: source('proofs/README.md'),
      },
    ],
    limitations: 'The P1 substitution and patch validity, matching-rule enforcement, and infinite aperiodicity are not proved. Float pruning and output equivalence also remain outside these results.',
  },
  'ammann-beenker': {
    summary: 'Lean proves the exact Ammann-Beenker tiles have unit edges and positive area, and that successful native exports contain such tiles.',
    evidence: [
      theorem('ammannTile_unit_edges_and_pos_area', 'proofs/TessellaComplex/Zeta8.lean'),
      theorem('native_renders_generated_tiles', 'proofs/TessellaNativeProofs/NativeAmmannBeenker.lean'),
    ],
    limitations: 'Float grid selection, viewport pruning, and global coverage or non-overlap are not proved.',
  },
};

const penroseP1Scope: TilingProofScope = {
  summary: 'Lean proves exact P1 outline edge lengths and checked coordinate bounds for successful exports within stated depth limits.',
  evidence: [
    {
      label: 'P1 proof status and hypotheses',
      href: source('proofs/README.md'),
    },
  ],
  limitations: 'P1 substitution and patch validity are not proved. Float pruning and arbitrary-precision intermediate computations remain outside the coordinate-bound results.',
};

export function getTilingProofScope(
  id: TilingType,
  params: PatternParameters = {}
): TilingProofScope {
  if (id === 'penrose' && params.penroseType === 'P1') return penroseP1Scope;
  return proofScopes[id];
}
