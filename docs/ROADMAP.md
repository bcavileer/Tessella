# Tessella roadmap

This is an unranked map of open directions, not a delivery queue or a set of
implementation commitments. **Books** classify mathematical worlds; their
order does not imply work sequence or priority. **Lenses** are shared
interaction modes. Scope each initiative independently; research can run in
parallel, but promotion into the product requires review.

## Current foundation

- The book index is at `/`, with Book I at `/book-1` and Book II at `/book-2`.
  Book I covers eleven uniform periodic tilings, Penrose P1/P2/P3 and
  Ammann–Beenker. The exact fixed periodic models tile the plane; P2/P3 have
  finite-wheel results; exact Ammann–Beenker and 5D Penrose cut-and-project
  models have plane-coverage results. See the [proof boundaries](../proofs/README.md).
- Book I has Part and Chapter routes, with embedded interactive figures for
  Chapters 2.1, 3.2 and 3.5. Their pinned states carry into Explore and Proof
  Scope; most chapter entries still need their publication content and figures.
- Lean generators are compiled through C to WebAssembly and shared by the
  browser, inspection tools and Worker. Supported periodic scenes can use
  Lean-emitted WGSL. See [architecture](ARCHITECTURE.md).
- P2/P3 generation uses a cancellable geometry Worker and fixed world scale.
  Rendering has Canvas, WebGL2 and WebGPU paths; navigation continuity has
  regression coverage, not a universal proof.
- Exact-model theorems do not establish all Float viewport queries, conversions,
  generator pruning, or GPU behavior. Tests and measurements cover bounded
  cases only. Repository code does not establish deployment state.
- Book II currently contains the E8 explorer at `/book-2/e8`.

## Books

### Book I · The Euclidean Plane

#### Periodic models and GPU

Extend exact proofs to the truncated-square vertex configurations and permitted
transforms, then connect those models to the runtime Float implementation.
For the periodic WGSL path, extend integer-intermediate safety beyond the
specialized hexagonal expression, including parametric truncated squares.
Separately establish emitter, edge-ownership and Float-error boundaries.
Measure generalized WGSL against equivalent Wasm workloads on named hardware,
including grid, startup and presentation.

#### Aperiodic generators

- Bridge P2/P3 Float-box pruning, seam pairing and seed sizing to the exact
  results; derive conversion-error bounds or use conservative certified
  alternatives.
- Prove P1 substitution, collision/bucket behavior and patch validity.
  Matching rules and aperiodicity are separate, larger theorems.
- Prove Ammann–Beenker Float viewport-query completeness and output accuracy;
  certify optional multigrid selection separately.

#### Cut-and-project and phasons

For Ammann–Beenker, improve bounded queries and investigate local phason flips;
exact plane coverage is proved, but Float viewport completeness and output
accuracy are not. For 5D Penrose, explore efficient queries and local flips.
Its exact plane-tiling proof is mathematics-only: substitution equivalence,
matching rules, aperiodicity and Float viewport completeness remain open. See
the [proof module guide](../proofs/README.md#module-guide).

#### Aperiodic monotiles

Research sourced Hat and Spectre constructions, including matching and
reflection conventions. Prototype an exact Lean generator and native export
with explicit tile identity; distinguish construction, finite-patch validity
and an aperiodicity proof.

#### Duals, symmetry and expanded families

Use the tile graph (see [Dynamics](#dynamics)) to construct and validate the
eleven Laves duals, including rhombille, Cairo and tetrakis square. Treat
continuous primal-to-dual morphing as a separate geometric problem; prove or
test coverage and non-overlap across the full parameter range. Later
directions include wallpaper-group overlays, Hankin Islamic stars,
symmetry-coupled Bezier edges, Truchet motifs, and 2-, 3-, 4- and 5-uniform
families. Verify classification counts before presenting them as facts.

#### Local-to-global deduction

Study finite patches that force regions or worms in cut-and-project tilings.
Ideas include Conway empires from intersecting internal-space cylinder sets,
repetition-radius behavior across slopes and minimal illegal patches. Bound
every finite search and do not claim infinite minimality from it. See
[research notes](RESEARCH.md#5-local-to-global-deduction).

### Book II · Higher Dimensions & Exceptional Symmetry

The `/book-2/e8` view projects the finite graph of the eight-dimensional
E8 root system onto a Coxeter plane. The subject is the higher-dimensional
root system and its exceptional symmetry; the plane is a way to view it, not
a 2D tiling. This differs from Book I cut-and-project models, whose higher-
dimensional constructions produce tilings of the Euclidean plane.

The root graph view remains outside the tiling registry. Exact results
also cover an Elser–Sloane 4D point-set model,
including Delone bounds and an exact decagonal slice. That mathematics-only
generator is separate from the `/e8` browser view. The E8 results do not
establish a polygon tiling or a Delone property for the raw 2D projection.
Bounded explorations include root inspection, plane rotation, shell counts,
the E4 identity, and exact inner-product filters. Investigate an E8
Coxeter-plane/6D-window construction as a separate research question, not a
guaranteed tiling. A standalone 600-cell or 24-cell explorer and 4D rotation
view remain separate directions; the 600-cell already appears in the exact
icosian root-shell correspondence.

Investigate Cohn–Elkies/Viazovska visualizations and sampled linear programs;
validate formulas, numerical stability, truncation and tail error. Sampled
signs or feasibility are not certified global inequalities or packing bounds.
See [research notes](RESEARCH.md#7-sphere-packing-e8-and-cohnelkies).

### Book III · Curved Space & Modular Geometry

Not started. Hyperbolic tessellations, Coxeter reflection groups, Apollonian
gaskets, Ford circles and quadratic-integer lattices each need an exact
model and a stated proof scope before a renderer. Hyperbolic rendering must
not reuse Euclidean culling or epsilon assumptions without proof.

### Book IV+ · Open Frontiers

Research leads only: Tribonacci/Rauzy windows, Voronoi/Delaunay duals,
Heesch numbers, Hadwiger–Nelson coloring, Kobon triangles, constrained
polyomino tilings, knots and braids, minimal surfaces, rigid origami and
information-theoretic connections. Check primary sources and definitions
before claims; distinguish research leads from product features and security
conclusions. See
[open problems](RESEARCH.md#8-open-problems-in-plane-geometry-and-tiling) and
[research connections](RESEARCH.md#6-research-connections-information-cryptography-and-complexity).

## Lenses

### Explore

Investigate far-coordinate precision, dense-view memory and rotation/zoom
reuse. Compare generation, P1 collision filtering, packing, transfer,
instancing, line cost and Worker startup against the Lean/Wasm path. Evaluate
flat buffers, parallel subdivision and indirect drawing as bounded
experiments. Require geometry and appearance parity across near/far,
dense/transformed cases, plus overflow, cancellation, device-loss and fallback
checks before promotion. Measure on identified hardware.

Prototype bounded camera motion and substitution zoom while preserving stable
world geometry. Explore independent color waves, hinged square/rhombus or
hexagon/kagome mechanisms and 2.5D extrusion. Define when a mode intentionally
changes topology or opens gaps; do not call every animation a valid plane
tiling. Prototype finite-patch diffraction with visible windowing, resolution
and finite-sample limits.

### Chapters

Book I has `/book-1/part/:partId` and `/book-1/chapter/:chapterId` routes, and
the current figure catalog pins reproducible tiling states for cross-lens
navigation. Embedded figures expose declared pattern controls, reset to their
pinned state, and link to Explore and Proof Scope. The open work is to develop
the remaining chapter content and figure catalog; keep the shared state and
proof boundary explicit as those pages grow.

### Proof Scope

Surface each figure's Proved / Open boundary from the statements in
[proofs/README.md](../proofs/README.md). Investigate reviewed theorem
blueprints, signature-drift checks, incomplete-proof detection and broader
axiom auditing. Keep automated proof assistance bounded and reviewed.
Separately identify a small reusable Lean/Mathlib contribution, check upstream
APIs and contribution requirements, and prepare a self-contained candidate
before any external submission.

### Dynamics

Design deterministic bounded tile identities and edge/vertex adjacency from
the exact generators. Specify boundary and incomplete-neighborhood behavior,
and how graph state survives pan, regeneration, zoom and export; the current
tolerance-based [inspector](../client/src/lib/tilings/inspection.ts) is not a
persistent graph.

- For the first Dynamics/CA chapter, pilot an authoritative Ammann–Beenker
  patch format that retains generator-owned tile IDs and exact $\mathbb{Z}^4$
  preimages, enabling stable tile identity and neighbor queries.
- When building the first GPU-resident Dynamics or 3D view, represent packed
  tile records and procedural lattice-generated geometry as distinct source
  types rather than relying on sentinel values.

Investigate adjacent-distinct coloring and bounded cellular automata with
explicit neighborhood, boundary and update semantics. Candidate experiments
include Penrose three-coloring, Game of Life, Lenia, reaction-diffusion,
turmites, Ising models, percolation and quantum walks. Validate each algorithm
and its claimed scope; do not infer gliders or isotropy from aperiodicity.
Background is in [research notes](RESEARCH.md#4-cellular-automata-on-aperiodic-tilings).

### Listen

Not started. Any sonification must be driven by the same graph and generator
state as Explore, so audio and picture cannot disagree.

### Make

Prototype kerf-compensated SVG and 3D-printable meshes on bounded validated
patches. Specify units, shared edges, tolerances, bevels and manufacturing
limits; validate with independent tools.

## Platform operations

Reassess Worker deployment, concurrency/cost limits, internationalization and
DNS/DNSSEC only when needed. A configured prebuild is not evidence that an
actual workspace or deployment has the expected state.

## Guardrails

- Preserve valid geometry and avoid abrupt wholesale P2/P3 changes during
  navigation. Keep generation separate from drawing.
- Keep transforms and appearance consistent across Canvas, GPU, permalinks,
  SVG and applicable Worker/export paths. Grout reveals background; grid
  follows original edges at screen-constant width. P1 polygons can be concave.
- Tie proof claims to exact statements and assumptions. Axiom checks, finite
  tests and hardware measurements answer different questions.
- Review changes incrementally. Do not commit, push, deploy or alter DNS without
  explicit authorization; do not infer production status from local code.
