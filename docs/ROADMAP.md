# Tessella roadmap

This is a prioritized direction, not a commitment to implement every idea.
Within each tier, milestones are ordered; later tiers can be researched in
parallel, but should not displace the next concrete milestone without review.
Each milestone needs its own scoped design and review before implementation.

## Current foundation

- The registry contains eleven uniform periodic tilings and the Penrose P1/P2/P3
  and Ammann-Beenker families, including `4.6.12`.
- Executable Lean generators compile through C to WebAssembly, shared by the
  browser, inspection tools and Worker. Supported periodic scenes can instead
  use Lean-emitted WGSL for direct WebGPU rendering. See
  [architecture](ARCHITECTURE.md).
- P2/P3 use fixed world-space scale and a cancellable geometry Worker;
  WebGPU/WebGL2 fills use a Canvas grid, with Canvas fallback. Navigation
  continuity has regression coverage; it is not a universal proof.
- Exact P2/P3 finite-wheel substitution, coverage and edge/pairing properties
  are proved under stated hypotheses. Periodic exact specifications have
  regularity and infinite-lattice edge-partner proofs. These are substantial
  results, not proofs of every runtime viewport or infinite tiling.
- Float pruning and conversion, P1 patch validity, Ammann-Beenker grid
  selection, periodic plane coverage and GPU output remain partially tested or
  unproved. See the precise [proof boundaries](../proofs/README.md#status).
- The educational atlas, inspection, appearance controls, exports and offline
  update flow exist; the Worker implementation includes inspection locally.
  Repository code does not establish what is currently deployed.

## Tier 0: complete and explain the foundation

### 0.1 Complete the uniform catalog

Add `4.6.12` (truncated trihexagonal), starting with an independently checked
exact cell and lattice. Extend the existing periodic specification, native
boundary, registry, education and emitted WGSL; use Wasm fallback wherever
the direct GPU path is unsupported. Follow the patterns in
[PeriodicTilings.lean](../proofs/TessellaExact/PeriodicTilings.lean),
[Entry.lean](../proofs/TessellaNative/Entry.lean), the
[registry](../client/src/lib/tilings/index.ts), and the
[WGSL emitter](../proofs/TessellaWgsl/Hexagonal.lean). A quadratic `√3`
representation is a candidate, not an assumption to substitute for deriving
and validating the cell.

**Status:** Implemented. The exact specification, generator, native boundary,
registry, education and WGSL integration are in place. Lean proves regularity
and infinite-lattice edge partners. Durable tests cover sampled coverage,
edge matching, vertex configurations, native generation, Worker inspection
and SVG export, UI selection/rendering, direct WebGPU parity, and Canvas/WebGL2
fallback parity. These checks are not a plane-coverage proof.

**Exit:** exact regularity and distinct edge partners are established in Lean;
independent tests check vertex configuration, sampled coverage and edge
matching; controls, inspection, exports, Worker and GPU/fallback parity are
checked. Do not equate these checks with a plane-coverage proof. Correct the
stale P3 first-level-only statement in the proof module guide; consider emitter
naming separately only if useful.

### 0.2 Make proof scope understandable in the atlas

Design a maintainable association between patterns, theorem statements,
assumptions and implementation boundaries. Surface concise, accurate
explanations in [About](../client/src/components/tiling-about.tsx) and
[Inspector](../client/src/components/tiling-inspector.tsx), distinguishing
exact model theorems from sampled diagnostics and runtime behavior.

**Exit:** each displayed claim links to an existing theorem or documented
test, identifies relevant hypotheses and limitations, and has focused tests
preventing stale or misleading claims. The inspector must not imply a sampled
patch proves the plane.

**Status:** Implemented. About and Inspector show theorem/test evidence and
explicit limits separately from sampled diagnostics. The claims do not state
that periodic edge pairing proves plane coverage or that P1/P2/P3 runtime
patches inherit every exact-model result.

## Tier 1: close the verification gap

### 1.1 Prove periodic plane tilings

Build a reusable argument for coverage, disjoint interiors and vertex
configurations of the existing periodic cells, then apply it to `4.6.12`.
Extend to permitted transforms and truncated-square parameters with their
actual domains. Indexed edge partners alone do not establish coverage.

**Exit:** Lean theorems explicitly state the geometric domains and establish
the three properties for each covered specification; any uncovered parameter,
Float implementation or host conversion remains documented as such.

**Status:** In progress. All eleven fixed exact uniform tilings, including
regular `4.8.8`, have kernel-checked certificates for whole-plane coverage
and pairwise-disjoint interiors. The half-plane regions are proved equal to
the convex hulls of their exact vertex lists. All eleven models now have
exhaustive cyclic vertex configurations at every vertex of their infinite
real-plane families. Exact coefficient inversion proves complete incidence;
the checked fans have positive turns, paired rays, no repeated corners and
exactly one half-plane wrap. The distinct `3.3.3.4.4` and `3.3.4.3.4`
arrangements are checked by cyclic order, not just polygon counts.
All eleven fixed models are also proved vertex-transitive under Euclidean
affine symmetries preserving their actual infinite polygon families. Explicit
kernel-checked certificates provide faithful finite point-group actions
(`D4`, `D6`, `D2`, or `C6`) and geometric lifts of every element. Generated
symmetry subgroups include every lattice translation and preserve the polygons.
Every pair of certified affine representatives composes to another
representative followed by an integer lattice translation, with the equality
proved at every plane point rather than just for linear parts.
A snub-square glide has no fixed point and squares to a lattice translation.
The elongated-triangular lattice is centered rectangular, not the proposed
primitive-rectangular `pmm` model. Geometric chirality of snub hexagonal is
proved for arbitrary polygon-family isometries, not just searched candidates.
Exhaustiveness of the generated symmetry groups and full wallpaper
classification remain separate, unproved claims.
The exact-real truncated-square family is proved for every
`0 < c < a/2`, and the renderer's exact cell is covered on the closed slider
interval `[0, 1]`, including its plain-square zero branch. Vertex
configurations for that parametric family and equivalence between it and
the runtime Float implementation remain open. Generic
homeomorphism transport now preserves both whole-plane tiling properties;
rigid motions and nonzero uniform scalings preserve the vertex-hull
interpretation as well. Isometries preserve edge lengths and dot products;
uniform scaling multiplies both squared lengths and dot products by its
squared factor. This is an exact mathematical result, not a Float/runtime
transform equivalence claim.

### 1.2 Connect proofs to the periodic GPU path

Extend the integer-intermediate safety work in
[PeriodicWgsl.lean](../proofs/TessellaExact/PeriodicWgsl.lean) beyond the
specialized hexagonal expression, including parametric truncated squares.
Investigate the emitter, ownership and Float error boundaries separately;
measure the generalized WGSL path against equivalent Wasm-backed workloads
on real hardware, including grid, startup and presentation.

**Exit:** accepted index ranges and proved versus tested boundaries are
explicit; shader/parity/fallback tests cover variants and limits. Publish
reproducible hardware measurements with device, workload and limitations;
software-renderer results are not hardware claims.

### 1.3 Strengthen aperiodic generators

Prioritize proof steps that connect the shipped generator to the exact model:

1. Bridge P2/P3 Float-box pruning, seam pairing and seed sizing to their
   unpruned exact theorems; establish numerical conversion error bounds or
   conservative certified alternatives.
2. Prove P1 substitution, collision/bucket behavior and patch
   coverage/non-overlap; investigate matching rules and aperiodicity as
   separate, larger theorems.
3. Prove the Ammann-Beenker cut-and-project Float viewport query complete
   and address Float output accuracy; exact accepted polygons now have
   whole-plane coverage and disjoint interiors for every shift. Certify the
   optional multigrid selection separately.

**Exit:** each result states precisely what the executable path guarantees,
including input and resource limits; theorem assumptions, remaining Float
gaps and independent regression tests are recorded in
[proofs/README.md](../proofs/README.md).

### 1.4 Contribute reusable work upstream

Identify a small, generally useful Lean/Mathlib contribution, such as a
quadratic or cyclotomic construction, geometry lemma, or toolchain improvement.
Check existing upstream APIs and contribution requirements before extracting.

**Exit:** a self-contained, tested and documented candidate is ready for
community review; any external submission requires separate authorization.

### 1.5 Strengthen proof-development safeguards

Explore human-reviewed theorem blueprints and signature-drift checks,
incomplete-proof detection and wider axiom auditing beyond the current headline
set. Use Lean compiler and goal feedback; assess Lean MCP, `lean4-skills` or
an orchestration tool such as OpenGauss only if a real proof task justifies it.
Consider isolated helper-lemma attempts and bounded escalation for difficult
goals without making an unattended proving system a prerequisite.

**Exit:** any adopted checks detect weakened statements and unfinished or
unexpectedly axiomatic proofs without claiming executable Lean must be
removed from the runtime. Document scope, limitations and reviewed exceptions.

## Tier 2: topology and living tilings

### 2.1 Establish stable identity and adjacency

Design bounded tile identities and edge/vertex adjacency, including boundary
and incomplete-neighborhood semantics, from the exact generators rather than
assuming the tolerance-based [inspector](../client/src/lib/tilings/inspection.ts)
already exposes a persistent graph. Decide how graph state survives pan,
regeneration, zoom and exports.

**Exit:** deterministic graph tests cover periodic and aperiodic patches,
shared edges, concave P1 shapes, incomplete boundaries and navigation; memory
budgets and failures are explicit.

### 2.2 Derive duals and investigate morphs

Use the graph to construct and validate the eleven Laves duals, including
rhombille, Cairo and tetrakis square. Treat continuous gap-free primal-to-dual
morphing as a separate geometric problem, not an automatic consequence of
having a graph.

**Exit:** independently checked dual incidence, face geometry and boundary
handling; any morph demonstrates coverage and non-overlap throughout its
parameter range or clearly states its limits.

### 2.3 Coloring and simulations

Investigate adjacent-distinct coloring, including Penrose three-coloring
work by Sibley and Wagon (2000), Babilon (2001) and McClure; verify
each algorithm and its scope. Start a bounded Game of Life experiment with
explicitly chosen edge or vertex neighborhoods, boundary behavior and
reproducible initial state. Explore Penrose Life, fractional and multi-ring
rules, Brian's Brain, Lenia, flood/wave fields, Gray-Scott reaction-diffusion,
Langton's Ant and other turmites. Longer-term graph-physics ideas include
Ising models, percolation and quantum walks. Background and leads are in
[research notes](RESEARCH.md#4-cellular-automata-on-aperiodic-tilings).

**Exit:** coloring checks every represented adjacency; simulation tests specify
rules, update order, missing neighbors and reproducibility. Claims about
gliders or isotropy require evidence, not inference from aperiodicity.

## Tier 3: new mathematical worlds

### 3.1 Exact aperiodic monotiles

Research sourced Hat and Spectre constructions and matching/reflection
conventions. Prototype an exact Lean generator and native export with explicit
tile identity, then investigate proof of the construction and aperiodicity.

**Exit:** an independently checked construction, bounded output and
coverage/overlap tests, with exact statements of what has and has not been
proved. Do not present a finite patch as an aperiodicity proof.

### 3.2 Cut-and-project and phasons

The 4D Ammann-Beenker window construction is the default, with multigrid
still selectable and two phason controls. Integer acceptance resolves
boundary ties by a fixed infinitesimal push; slider shifts are proved
nonsingular. The exact window, candidate coordinate bounds and integer-box
enumeration have proofs. Exact accepted renderer-vertex polygons cover the
plane with disjoint interiors for every exact shift, including singular
tie-break cases. Float viewport-query completeness and Float output accuracy
remain unproved. Sampled runtime tests do not prove these Float properties.
The default may change older
links that omitted a construction.

The 5D Penrose mathematics-only tiling proof is complete. Its exact integer-box
generator uses quadratic facet comparisons and preserves the diagonal layer
lost by cyclotomic page projection. Lean checks the projection reconstruction,
four-layer restriction for zero-sum shifts, finite tie-break stability,
unit edges, 36/72-degree acute dot products and positive signed area.
The twenty-facet window equals the hidden projection of the open five-cube,
and four strict corner tests equal the complementary 3D parallelepiped.
Constructive irrational pushes exclude triple grid concurrence; a compact
coordinate bound supports finite tie-break transfer. The convex hulls of the
actual emitted vertices cover the whole plane with disjoint topological
interiors for every exact shift, including singular tie-break cases.
Independent tests exercise singular and nonsingular shifts and resource caps.
The four-layer restriction is not a separate slice-polygon classification;
substitution equivalence, matching rules, aperiodicity and Float viewport
completeness remain unproved. Wasm/browser integration is deferred to the
separately planned UI redesign.

Continue investigating efficient bounded queries and local phason flips;
an E8 Coxeter-plane/6D-window projection and potential 30-fold structure are
further research questions, not a guaranteed tiling.

**Exit:** specify which tiling is generated, window and boundary conventions,
determinism, coverage, query costs and resource limits; test overlapping views
and compare to independent references. Never imply arbitrary-distance queries
are free or silently change existing navigation.

### 3.3 E8 projection explorer

**Status:** Initial spike implemented on a standalone `/e8` route. The separate
WebGPU explorer projects the finite first E8 shell in a fixed Coxeter plane.
Lean proves the 240-root shell, the 6,720 nearest-neighbor edges, evenness,
determinant one and self-duality; numerical projection and GPU behavior are
tested separately. This finite graph is not a cut-and-project tiling and does
not implement a six-dimensional acceptance window.

The mathematics-only icosian bridge now identifies the integral icosian order
with E8 using the weighted physical/internal form. It proves that the 240
roots project to a normalized unit 600-cell and its `φ`-scaled copy, with
orthogonal Euclidean radii scaled by `√(1 - 1/√5)`, and that the 120 unit
icosians form a faithfully represented quaternion group. A strict exact
4D window now uses Galois-conjugated normals and is proved equivalent to its
real half-space definition; the normals form a coordinate-swapped 600-cell.
Its accepted icosians are preserved by left and right unit actions,
conjugation and `φ`-inflation (inclusion). For every positive normalized
inradius `R`, the accepted physical point set is proved non-periodic and
Delone, with separation `1/(4R)` and covering radius
`12φ^(2(max(0, ceil(8/R)) + 1))`. The finite physical-cube query has proved
soundness/completeness and a pre-allocation resource guard; its brute-force
basis bound is conservative, not an efficient runtime implementation.
This is a verified quasicrystalline Delone point set, not a polygon tiling.
Kernel-checked counterexamples show that the existing fixed E8 Coxeter
element and its cube do not preserve the chosen icosian physical/internal
splitting. The 4D-to-2D bridge therefore uses an explicit integral E8
isometry, certified on all 240 roots, that conjugates the fixed Coxeter
element to the `φ`-linear icosian Coxeter element `x ↦ a x b` (`a` of order
5, `b` of order 6; exact order 30). Its cube is left multiplication by an
order-10 unit `u` with `u² = φu - 1`. An exact orthogonal projection with
coefficients in `ℚ(√5)` onto the plane spanned by `1` and `u` commutes with
that rotation, so the fixed Coxeter cube acts on every projected root as the
physical decagonal rotation. The planar slice of the point set has ten-fold
symmetry, is preserved by `φ`-inflation, and inherits uniform discreteness;
its relative denseness, and any Delone property of the raw 2D projection,
are not claimed. This completes the mathematics-only E8 cut-and-project
scope; browser and Wasm integration of it are deferred.

The current `/e8` view is a minimal spike rather than a fully integrated UI
feature. Further work includes integrating it into Tessella's visual shell
(shared header chrome, theme toggle, shadcn/Radix controls, and an E8
About/Proof Scope dialog matching the atlas while staying separate from the 2D
tiling registry), as well as investigating other shell counts, the E4 identity,
ring and inner-product filters, root inspection and interactive 8D plane
rotation. Candidate Lean additions include the five distinct pairwise root
inner products and `Θ_E8 = E₄` shell counts (`240 σ₃(k)`) for small `k`. See
[research notes](RESEARCH.md#7-sphere-packing-e8-and-cohnelkies).

**Exit:** exact root and edge counts and invariants have independent checks
and clearly scoped Lean theorems; projection and plane rotation have
reproducible numerical checks and accessible controls. Measure frame rate on
named hardware before making a performance claim.

### 3.4 Diffraction and packing

Prototype finite-patch Fourier/reciprocal-space visualization, with windowing,
resolution and finite-sample limitations made visible. Explore square and
hexagonal circle-packing/Voronoi overlays and exact lattice-density proofs
(`π/4` for `ℤ²`, `π/(2√3)` for `A₂`).
Potential controls include lattice basis vectors, inscribed circles, kissing
points, density and kissing-number readouts; investigate multi-radius packings
for other periodic tilings. Compare periodic, quasiperiodic and random
examples and use the audio/harmonics analogy as educational intuition, not
as proof that a wave pattern constructs a specific tiling.

**Exit:** known periodic cases and controlled synthetic signals validate the
visualization; explain that finite spectra are not proofs of infinite Bragg
peaks or aperiodicity. State the lattice and normalization for density claims.

### 3.5 Cohn-Elkies and Viazovska exploration

Explore q-series, quadrature and sampled linear programming. Independently
validate formulas, numerical stability, truncation, tail errors and behavior
at singular limits before relying on an implementation. Explore interactive
plots of `a`, `b`, `f` and Fourier-transform functions, a rescaled tail and
A2/E8 shell comparison; investigate
cross-dimensional sampled LP experiments with their limits clearly labeled.
Separately scope a Lean lattice Cohn-Elkies statement with all required analytic
assumptions; the extension to arbitrary packings is a further theorem.

**Exit:** a visualization reports its numerical domain and error evidence;
sampled signs, sampled LP feasibility and finite sums are never labeled
certified global inequalities, rigorous upper bounds or proofs.

### 3.6 Local-to-global deduction

Explore what finite patches force in cut-and-project tilings. Ideas include
interactive Conway **empires** built from intersecting cylinder sets in
internal space, and minimal patches that force a region or worm. Compare
repetition radius `R(r)` across slopes with small and large continued-fraction
partial quotients. Investigate Tribonacci/Rauzy-fractal windows and
**minimal illegal patches**: patches that are locally valid but whose
cylinder-set intersection is empty. Details are in
[research notes](RESEARCH.md#5-local-to-global-deduction).

**Exit:** each visualization states the tiling, window and boundary
conventions and computes forced regions exactly or with stated error
bounds. Finite searches for minimal patches report their search bounds and
do not claim minimality beyond them.

## Tier 4: performance, motion and making

### 4.1 High-scale GPU and resilience

Investigate far-coordinate precision in experimental
[Penrose compute](../client/src/lib/gpu-penrose-compute.ts), using a
CPU-prefix, higher-precision representation or another measured approach.
Separately investigate GPU grid equivalence, dense-view memory limits and
rotation/zoom reuse. Reassess generation, P1 collision filtering, packing,
transfer, instancing, line cost and Worker startup against the current
Lean/Wasm pipeline. For compute, evaluate flat buffers, parallel subdivision
passes and indirect drawing; compare direct periodic fragment/pentagrid
experiments as distinct approaches rather than silently replacing patches.
Prior captures identify possible raster and overdraw effects; they do not
establish the cause of the 1x appearance or a general fix.

**Exit:** bounded GPU experiments demonstrate geometry and appearance parity
against the existing path over near/far, dense and transformed cases; test
overflow, cancellation, device loss and fallback. Measure generation, upload,
grid, presentation and peak memory on identified hardware before promotion.

### 4.2 Kinetic and expanded geometry

Prototype a smooth, bounded wandering camera and substitution zoom while
preserving stable world geometry. Explore independent color waves, including
the fiber-optic effect, alongside existing rotation and color animation.
Later investigate square-to-rhombus and hexagon-to-kagome hinged/auxetic
mechanisms; Hankin
Islamic star contact-angle sweeps; Escher-like symmetry-coupled Bezier edge
deformations; Truchet motif rotations; and cursor-responsive 2.5D tile
extrusion. Investigate overlays for the 17 wallpaper groups and Poincare-disk
hyperbolic tilings with Mobius drift. Technique notes are in
[research notes](RESEARCH.md#3-animating-locked-tilings).

After the uniform catalog, explore 2-, 3-, 4- and 5-uniform tilings, convex
pentagon and hexagon families, and triangle/quadrilateral families. Published
classification counts, including 15 pentagon families, need independent
verification before becoming product claims. Define which modes intentionally
open gaps or change topology instead of calling every animation a valid plane
tiling.

**Exit:** each mode has explicit continuity, validity, accessibility,
sharing and export semantics; review visual behavior before broad rollout.

### 4.3 Fabrication

Explore kerf-compensated SVG and 3D-printable tile meshes with configurable
tolerances, bevels and interlocking notches, beginning with a bounded validated
patch.

**Exit:** document units, duplicate/shared edges, kerf conventions and
manufacturing limits; validate output with independent tools and physical
samples before describing it as fabrication-ready.

### 4.4 Operations and release

Reassess Worker deployment state, concurrency/cost limits, internationalization
and any DNS/DNSSEC work only when needed. A configured Codespaces prebuild is
not proof that an actual prebuilt workspace contains every dependency.

**Exit:** deployment, DNS and production changes receive separate approval;
validate the actual target environment rather than inferring it from code.

### 4.5 Exploratory mathematics and native graphics

Explore possible educational visualizations or bounded computational
experiments for Heesch numbers,
convex aperiodic monotiles, low-dimensional translational tilings,
Hadwiger-Nelson coloring, Kobon triangles and constrained square/rectangle
or polyomino tilings. Check current primary sources and precise definitions
before describing any problem as open or claiming a bound. See
[open problems](RESEARCH.md#8-open-problems-in-plane-geometry-and-tiling).

Investigate links between aperiodic order and information. These include
Penrose and monotile quantum error-correcting codes, quasicrystal stream
ciphers such as the 2025 Vernam proposal, which could be analyzed for
local-predictability weaknesses, Penrose visual secret sharing and the
complexity of tiling problems. Treat any cipher analysis as research, not a
security claim. See
[research connections](RESEARCH.md#6-research-connections-information-cryptography-and-complexity).

The `wgpu-hal`/Vulkan/DX12 native tessellation-interop discussion and potential
WebGPU/Chromium upstream reproductions are research leads if a concrete native
use case or browser limitation emerges; they are not prerequisites for the
browser renderer. Evaluate device features, synchronization, measurements and
upstream APIs before adopting an implementation.

**Exit:** any experiment states its bounded question and independent
validation; finite searches do not resolve an infinite or open problem.

## Guardrails

- Preserve valid geometry and avoid abrupt wholesale P2/P3 changes during
  navigation. Keep generation separate from drawing.
- Keep transforms and appearance consistent across Canvas, GPU, permalinks,
  SVG and applicable Worker/export paths. Grout reveals background; grid
  follows original edges at screen-constant width. P1 polygons can be concave.
- Keep proof claims tied to exact statements and assumptions. Headline axiom
  checks, finite tests and hardware measurements answer different questions.
- Review changes incrementally. Do not commit, push, deploy or alter DNS without
  explicit authorization; do not infer production status from local code.
