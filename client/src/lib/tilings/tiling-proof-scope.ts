import type { PatternParameters, TilingType } from '@/types/tiling';

interface TilingProofEvidence {
  label: string;
  theorem: string;
  path: string;
}

interface ProofTier {
  status: 'proved' | 'partial' | 'open';
  summary: string;
  evidence: readonly TilingProofEvidence[];
}

interface ModelScope {
  exactModel: ProofTier;
  runtimeCorrespondence: ProofTier;
  limitations: string;
}

const PERIODIC_GEOMETRY = 'TessellaProofs/Periodic/TilingsGeometry.lean';
const PERIODIC_SPECS = 'TessellaExact/PeriodicTilings.lean';
const VERTEX_CONFIG = 'TessellaProofs/Periodic/VertexConfig.lean';
const TRUNCATED_SQUARE = 'TessellaProofs/Periodic/TruncatedSquare.lean';
const TRUNCATED_SQUARE_COVER = 'TessellaProofs/Periodic/TruncatedSquareCover.lean';
const PENROSE_COVERAGE = 'TessellaProofs/Penrose/Coverage.lean';
const AMMANN_WINDOW = 'TessellaProofs/AmmannBeenker/Window.lean';
const AMMANN_WINDOW_RUNTIME = 'TessellaProofs/Runtime/AmmannBeenkerWindow.lean';

function theorem(name: string, path: string): TilingProofEvidence {
  return { label: `Lean theorem: ${name}`, theorem: name, path };
}

const viewportVerified: ProofTier = {
  status: 'open',
  summary: 'No proof shows that the displayed patch covers the viewport without gaps or overlaps.',
  evidence: [],
};

const periodicRuntime: ProofTier = {
  status: 'partial',
  summary: 'The native generator rejects non-finite inputs. A returned lattice window respects the host-supplied cell limit, and coordinates that pass the integer checks fit in signed 64 bits.',
  evidence: [
    theorem('rejects_nonfinite_inputs', 'TessellaProofs/Runtime/Periodic.lean'),
    theorem('pointFitsInt64_sound', 'TessellaProofs/Runtime/Periodic.lean'),
    theorem('native_window_count_le', 'TessellaProofs/Runtime/Periodic.lean'),
  ],
};

function periodicScope(spec: string, path = PERIODIC_SPECS): ModelScope {
  return {
    exactModel: {
      status: 'proved',
      summary: 'For the fixed exact model, Lean proves regular tile geometry, reversed edge partners, the cyclic vertex configuration, and that the polygons cover the plane with pairwise-disjoint interiors.',
      evidence: [
        theorem(`${spec}_polygons_tile_plane`, PERIODIC_GEOMETRY),
        theorem(`${spec}_tiles_plane`, PERIODIC_GEOMETRY),
        theorem(`${spec}_cell_regular`, path),
        theorem(`${spec}_infinite_lattice_edge_partners`, path),
        theorem(`${spec}_real_vertex_configuration`, VERTEX_CONFIG),
      ],
    },
    runtimeCorrespondence: periodicRuntime,
    limitations: 'These exact-model results do not establish equivalence to runtime Float output.',
  };
}

const triangular = periodicScope('triangular');
const truncatedTrihexagonal = periodicScope('truncatedTrihexagonal');

const periodic: Record<Exclude<TilingType, 'penrose' | 'ammann-beenker'>, ModelScope> = {
  square: periodicScope('square'),
  triangular: {
    ...triangular,
    limitations: 'The exact model is equilateral; non-equilateral runtime choices and equivalence to runtime Float output are not covered.',
  },
  hexagonal: periodicScope('hexagonal'),
  'truncated-square': {
    exactModel: {
      status: 'partial',
      summary: 'For every exact-real cut 0 < c < a/2, Lean proves that the polygons cover the plane with pairwise-disjoint interiors. The exact model covers the full slider interval [0, 1], with ordinary squares at zero cut.',
      evidence: [
        theorem('truncatedSquare_polygons_tile_plane', PERIODIC_GEOMETRY),
        theorem('tilePolygons_tile_plane', TRUNCATED_SQUARE_COVER),
        theorem('slider_tilePolygons_tile_plane', TRUNCATED_SQUARE_COVER),
        theorem('slider_zero_squarePolygons_tile_plane', TRUNCATED_SQUARE_COVER),
        theorem('closed_slider_tilePolygons_tile_plane', TRUNCATED_SQUARE_COVER),
        theorem('rendererCell_eq', TRUNCATED_SQUARE),
        theorem('rendererCell_proper_cut', TRUNCATED_SQUARE),
        theorem('strict_turns', TRUNCATED_SQUARE),
        theorem('signedArea2_pos', TRUNCATED_SQUARE),
        theorem('infinite_edge_partners', TRUNCATED_SQUARE),
        theorem('zero_cut_octagon', TRUNCATED_SQUARE),
      ],
    },
    runtimeCorrespondence: periodicRuntime,
    limitations: 'The parametric vertex configuration and equivalence to the runtime Float implementation, including its c < 1e-9 square fallback, are not proved.',
  },
  trihexagonal: periodicScope('trihexagonal'),
  'elongated-triangular': periodicScope('elongatedTriangular'),
  'snub-hexagonal': periodicScope('snubHexagonal'),
  'truncated-hexagonal': periodicScope('truncatedHexagonal'),
  'snub-square': periodicScope('snubSquare'),
  rhombitrihexagonal: periodicScope('rhombitrihexagonal', 'TessellaExact/Rhombitrihexagonal.lean'),
  'truncated-trihexagonal': {
    ...truncatedTrihexagonal,
    exactModel: {
      ...truncatedTrihexagonal.exactModel,
      summary: 'In the exact 4.6.12 model a square, hexagon and dodecagon meet at every vertex. Lean proves that the polygons cover the plane with pairwise-disjoint interiors.',
      evidence: [
        ...truncatedTrihexagonal.exactModel.evidence,
        theorem('truncatedTrihexagonal_vertex_incidence_in_window', PERIODIC_SPECS),
      ],
    },
    limitations: 'These results apply to the named exact 4.6.12 specification; equivalence to runtime Float output is not proved.',
  },
};

const penroseP1: ModelScope = {
  exactModel: {
    status: 'partial',
    summary: 'Lean proves a common length for the P1 outline edges in the exact model.',
    evidence: [theorem('outline_edge_normSq', 'TessellaProofs/Penrose/P1.lean')],
  },
  runtimeCorrespondence: {
    status: 'partial',
    summary: 'Successful native exports render the planned tiles and their exact outline coordinates satisfy signed 64-bit bounds before Float conversion.',
    evidence: [theorem('p1_export_int64_safe', 'TessellaProofs/Runtime/P1.lean')],
  },
  limitations: 'P1 substitution and patch validity are not proved. Float pruning and arbitrary-precision intermediate computations remain outside the coordinate-bound results.',
};

function penroseScope(variant: 'P1' | 'P2' | 'P3'): ModelScope {
  if (variant === 'P1') return penroseP1;

  return {
    exactModel: {
      status: 'partial',
      summary: `In the exact ${variant} model, Lean proves that finite subdivisions cover their starting triangles and have pairwise-disjoint interiors.`,
      evidence: [
        theorem(`${variant.toLowerCase()}_finite_levels_cover`, PENROSE_COVERAGE),
        theorem(`${variant.toLowerCase()}_finite_levels_disjoint`, PENROSE_COVERAGE),
      ],
    },
    runtimeCorrespondence: {
      status: 'partial',
      summary: `If input validation passes and no subdivision level exceeds the size limit, the checked ${variant} export renders the recursive Float-box-pruned halves.`,
      evidence: [theorem(`penrose${variant}Checked_eq_renderPruned`, `TessellaProofs/Runtime/${variant}.lean`)],
    },
    limitations: 'Matching rules and infinite aperiodicity are not proved. Float pruning, seam pairing and seed sizing are not verified against the exact model.',
  };
}

const ammannTileGeometry = theorem('ammannTile_unit_edges_and_pos_area', 'TessellaProofs/AmmannBeenker/Zeta8.lean');

const ammannMultigrid: ModelScope = {
  exactModel: {
    status: 'partial',
    summary: 'Lean proves that the exact Ammann–Beenker tiles have unit edges and positive area.',
    evidence: [ammannTileGeometry],
  },
  runtimeCorrespondence: {
    status: 'partial',
    summary: 'Successful multigrid exports render the generated tiles, with the proved edge lengths and positive area before Float conversion.',
    evidence: [theorem('native_renders_generated_tiles', 'TessellaProofs/Runtime/AmmannBeenker.lean')],
  },
  limitations: 'Float grid selection, viewport pruning, and global coverage or non-overlap are not proved. The ambiguity guard can refuse small viewports near world-coordinate magnitude 1e9.',
};

const ammannCutAndProject: ModelScope = {
  exactModel: {
    status: 'proved',
    summary: 'For every exact shift, including singular tie-break cases, Lean proves that the accepted Ammann–Beenker polygons cover the plane with pairwise-disjoint interiors. The slider shifts avoid boundary ties.',
    evidence: [
      theorem('nonnegSqrt2_iff', AMMANN_WINDOW),
      theorem('accepted_iff_strict_margins', AMMANN_WINDOW),
      theorem('accepted_iff_mem_interior', 'TessellaProofs/AmmannBeenker/Geometry.lean'),
      theorem('slider_margins_nonsingular', AMMANN_WINDOW),
      theorem('mem_generateBox_iff', AMMANN_WINDOW),
      theorem('accepted_faces_interior_unique_all', 'TessellaProofs/AmmannBeenker/Disjoint.lean'),
      theorem('accepted_faces_cover_plane', 'TessellaProofs/AmmannBeenker/Cover.lean'),
      theorem('accepted_faces_polygons_tile_plane', 'TessellaProofs/AmmannBeenker/Polygon.lean'),
      theorem('generated_polygons_interiors_disjoint', 'TessellaProofs/AmmannBeenker/Polygon.lean'),
      ammannTileGeometry,
    ],
  },
  runtimeCorrespondence: {
    status: 'proved',
    summary: 'A successful cut-and-project export renders exactly the accepted faces in the integer query box selected by the native viewport calculation.',
    evidence: [theorem('native_renders_accepted_faces', AMMANN_WINDOW_RUNTIME)],
  },
  limitations: 'Float viewport-query completeness and Float output accuracy are not proved. The plane-tiling result concerns the exact accepted family, not every rendered viewport.',
};

export function getTilingProofScope(id: TilingType, params: PatternParameters = {}) {
  const scope = id === 'penrose' ? penroseScope(params.penroseType ?? 'P3')
    : id === 'ammann-beenker' ? (params.ammannConstruction === 'multigrid' ? ammannMultigrid : ammannCutAndProject)
    : periodic[id];

  return { ...scope, viewportVerified };
}
