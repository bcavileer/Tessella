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
const PERIODIC_GEOMETRY = 'proofs/TessellaComplex/PeriodicTilingsGeometry.lean';
const PERIODIC_SPECS = 'proofs/TessellaExact/PeriodicTilings.lean';

function source(path: string): string {
  return `${REPOSITORY}/${path}`;
}

function theorem(label: string, path: string): TilingProofEvidence {
  return { label: `Lean theorem: ${label}`, href: source(path) };
}

function periodicScope(
  spec: string,
  path = PERIODIC_SPECS,
  applicability = 'These results concern the named exact cell, not every runtime option or its Float output.'
): TilingProofScope {
  return {
    summary: 'For the exact periodic specification, Lean proves that the vertex polygons and their lattice translates cover the plane with pairwise-disjoint interiors. It also proves regular tile geometry and distinct reversed-edge partners.',
    evidence: [
      theorem(`${spec}_polygons_tile_plane`, PERIODIC_GEOMETRY),
      theorem(`${spec}_tiles_plane`, PERIODIC_GEOMETRY),
      theorem(`${spec}_cell_regular`, path),
      theorem(`${spec}_infinite_lattice_edge_partners`, path),
    ],
    limitations: `This does not prove the vertex configuration. ${applicability}`,
  };
}

const proofScopes: Record<TilingType, TilingProofScope> = {
  square: periodicScope('square'),
  triangular: periodicScope(
    'triangular',
    PERIODIC_SPECS,
    'The specification is equilateral; non-equilateral runtime choices and equivalence to runtime Float output are not covered.'
  ),
  hexagonal: periodicScope('hexagonal'),
  'truncated-square': {
    summary: 'For every exact-real cut 0 < c < a/2, Lean proves that the vertex polygons and their lattice translates cover the plane with pairwise-disjoint interiors. The exact renderer model is proved for the full slider interval [0, 1], including ordinary squares at zero cut.',
    evidence: [
      theorem('truncatedSquare_polygons_tile_plane', PERIODIC_GEOMETRY),
      theorem('tilePolygons_tile_plane', 'proofs/TessellaComplex/TruncatedSquareCover.lean'),
      theorem('slider_tilePolygons_tile_plane', 'proofs/TessellaComplex/TruncatedSquareCover.lean'),
      theorem('slider_zero_squarePolygons_tile_plane', 'proofs/TessellaComplex/TruncatedSquareCover.lean'),
      theorem('closed_slider_tilePolygons_tile_plane', 'proofs/TessellaComplex/TruncatedSquareCover.lean'),
      theorem('rendererCell_eq', 'proofs/TessellaComplex/TruncatedSquare.lean'),
      theorem('rendererCell_proper_cut', 'proofs/TessellaComplex/TruncatedSquare.lean'),
      theorem('strict_turns', 'proofs/TessellaComplex/TruncatedSquare.lean'),
      theorem('signedArea2_pos', 'proofs/TessellaComplex/TruncatedSquare.lean'),
      theorem('infinite_edge_partners', 'proofs/TessellaComplex/TruncatedSquare.lean'),
      theorem('zero_cut_octagon', 'proofs/TessellaComplex/TruncatedSquare.lean'),
    ],
    limitations: 'These are exact-real theorems. Equivalence to the runtime Float implementation, including its c < 1e-9 square fallback and Float translations, and the parametric vertex configuration are not proved.',
  },
  trihexagonal: periodicScope('trihexagonal'),
  'elongated-triangular': periodicScope('elongatedTriangular'),
  'snub-hexagonal': periodicScope('snubHexagonal'),
  'truncated-hexagonal': periodicScope('truncatedHexagonal'),
  'snub-square': periodicScope('snubSquare'),
  rhombitrihexagonal: periodicScope(
    'rhombitrihexagonal',
    'proofs/TessellaExact/Rhombitrihexagonal.lean'
  ),
  'truncated-trihexagonal': {
    summary: 'For the exact 4.6.12 periodic model, Lean proves that the convex hulls of its six vertex polygons cover the plane with pairwise-disjoint interiors. It also proves regular geometry, edge partners, and square-hexagon-dodecagon incidence at every base-cell vertex.',
    evidence: [
      theorem('truncatedTrihexagonal_polygons_tile_plane', PERIODIC_GEOMETRY),
      theorem('truncatedTrihexagonal_tiles_plane', PERIODIC_GEOMETRY),
      theorem('truncatedTrihexagonal_vertex_incidence_in_window', PERIODIC_SPECS),
      theorem('truncatedTrihexagonal_infinite_lattice_edge_partners', PERIODIC_SPECS),
    ],
    limitations: 'These results apply to the named exact 4.6.12 specification; equivalence to runtime Float output is not proved.',
  },
  penrose: {
    summary: 'Lean proves finite substitution-level coverage and disjointness for the exact P2 and P3 models. These are mathematical-model results, not a proof of all rendered patches.',
    evidence: [
      theorem('p2_finite_levels_disjoint', 'proofs/TessellaProofs/Coverage.lean'),
      theorem('p3_finite_levels_disjoint', 'proofs/TessellaProofs/Coverage.lean'),
    ],
    limitations: 'The P1 substitution and patch validity, matching-rule enforcement, and infinite aperiodicity are not proved. Float pruning and output equivalence also remain outside these results.',
  },
  'ammann-beenker': {
    summary: 'Lean proves the exact Ammann-Beenker tiles have unit edges and positive area, and that successful native exports contain such tiles.',
    evidence: [
      theorem('ammannTile_unit_edges_and_pos_area', 'proofs/TessellaComplex/Zeta8.lean'),
      theorem('native_renders_generated_tiles', 'proofs/TessellaNativeProofs/NativeAmmannBeenker.lean'),
    ],
    limitations: 'Float grid selection, viewport pruning, and global coverage or non-overlap are not proved. The conservative ambiguity guard can refuse small viewports near world-coordinate magnitude 1e9; cut-and-project avoids this grid-selection guard.',
  },
};

const penroseP1Scope: TilingProofScope = {
  summary: 'Lean proves exact P1 outline edge lengths and checked coordinate bounds for successful exports within stated depth limits.',
  evidence: [
    theorem('outline_edge_normSq', 'proofs/TessellaComplex/P1.lean'),
    theorem('p1_export_int64_safe', 'proofs/TessellaNativeProofs/NativeP1.lean'),
  ],
  limitations: 'P1 substitution and patch validity are not proved. Float pruning and arbitrary-precision intermediate computations remain outside the coordinate-bound results.',
};

const ammannWindowScope: TilingProofScope = {
  summary: 'For every exact shift, including singular tie-break cases, Lean proves that accepted Ammann-Beenker renderer-vertex polygons cover the plane with pairwise-disjoint interiors. The bounded generator emits exactly the accepted faces in its integer query box; the window and per-tile geometry are also proved.',
  evidence: [
    theorem('nonnegSqrt2_iff', 'proofs/TessellaComplex/AmmannBeenkerWindow.lean'),
    theorem('accepted_iff_strict_margins', 'proofs/TessellaComplex/AmmannBeenkerWindow.lean'),
    theorem('accepted_iff_mem_interior', 'proofs/TessellaComplex/AmmannBeenkerGeometry.lean'),
    theorem('slider_margins_nonsingular', 'proofs/TessellaComplex/AmmannBeenkerWindow.lean'),
    theorem('mem_generateBox_iff', 'proofs/TessellaComplex/AmmannBeenkerWindow.lean'),
    theorem('accepted_faces_interior_unique_all', 'proofs/TessellaComplex/AmmannBeenkerDisjoint.lean'),
    theorem('accepted_faces_cover_plane', 'proofs/TessellaComplex/AmmannBeenkerCover.lean'),
    theorem('accepted_faces_polygons_tile_plane', 'proofs/TessellaComplex/AmmannBeenkerPolygon.lean'),
    theorem('generated_polygons_interiors_disjoint', 'proofs/TessellaComplex/AmmannBeenkerPolygon.lean'),
    theorem('ammannTile_unit_edges_and_pos_area', 'proofs/TessellaComplex/Zeta8.lean'),
  ],
  limitations: 'Float viewport-query completeness and Float output accuracy are not proved. The plane-tiling result concerns the exact accepted family, not every rendered viewport. Comparisons with multigrid and sampled coverage are tests, not proofs.',
};

export function getTilingProofScope(
  id: TilingType,
  params: PatternParameters = {}
): TilingProofScope {
  if (id === 'penrose' && params.penroseType === 'P1') return penroseP1Scope;
  if (id === 'ammann-beenker' && params.ammannConstruction !== 'multigrid') return ammannWindowScope;
  return proofScopes[id];
}
