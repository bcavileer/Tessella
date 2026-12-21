# Tessella roadmap

## Current focus

The default main track is:

1. Bring **Number Theory I · Numbers on the Line** to the standard in the
   [Author guide](../.github/agents/Author.agent.md), one chapter at a time.
2. Then take **Geometry I · Periodic Tilings & Symmetry** one chapter at a
   time, starting with *Clock turns*.

This is a compass, not a lock. Exploratory detours and standalone topics are
welcome at any time; this section is where the main track resumes afterwards.
The sections below record what exists and what could come later. They are not
an order of work.

## Current foundation

- Tessella uses a four-layer editorial hierarchy (**Series → Book → Part →
  Chapter**) with a non-exclusive, many-to-many **MSC2020** subject graph on
  top (anchored by [`references/MSC_2020.csv`](../references/MSC_2020.csv)). Only books with real
  authored content or a live interactive explorer are published in the UI;
  unauthored series remain here rather than shipping as empty stub pages.
- Series are permanent macro-level branches, not names for current book
  collections. The full target map is Foundations, Logic & Verification
  (`foundations`: 03, 68V); Algebra (`algebra`: 06, 08, 12–22); Number Theory
  (`number-theory`: 11); Discrete Mathematics & Combinatorics (`discrete`: 05);
  Geometry (`geometry`: 51, 52, 53); Topology (`topology`: 54–58); Analysis
  (`analysis`: 26–33, 40–47); Differential Equations & Dynamics (`dynamics`:
  34, 35, 37, 49); Probability & Statistics (`probability`: 60, 62);
  Computation & Numerical Analysis (`computation`: 65, 68); and Mathematical
  Physics & Applied Math (`applied`: 70–94). Only Series with published books
  are instantiated. There is no Misc Series: general/history material belongs
  in Field Notes or Foundations, while bridge fields have one primary Series
  plus secondary MSC2020 codes. MSC 14 or 90–94 are possible future seams, not
  additional active branches.
- Reader routes are Series-independent and Book-rooted: `/` (with shareable
  `/?msc=<code|area>` filtering by MSC2020 subject, grouped by area and
  searchable), `/books/:book`, `/books/:book/parts/:part`,
  `/books/:book/chapters/:chapter`, `/instruments/:slug`, `/proofs`, and
  `/source/:module`.
- Live books today:
  - *Number Theory* — **Number Theory I · Numbers on the Line**
    (`/books/numbers-on-the-line`).
  - *Geometry* — **Geometry I · Periodic Tilings & Symmetry**
    (`/books/periodic`), **Geometry II · Aperiodic Order**
    (`/books/aperiodic`), and **Geometry III · $E_8$ & Exceptional Symmetry**
    (`/books/e8`).
  - *Foundations, Logic & Verification* — **Foundations, Logic & Verification I · Proof & Verification**
    (`/books/proof-and-verification`).
- Planar tilings cover eleven uniform periodic tilings, Penrose P1/P2/P3 and
  Ammann–Beenker. The exact fixed periodic models tile the plane; P2/P3 have
  finite-wheel results; exact Ammann–Beenker and 5D Penrose cut-and-project
  models have plane-coverage results. See the [proof boundaries](../proofs/README.md).
- *Moves that change nothing* in *Periodic Tilings & Symmetry* and the five
  chapters of *Numbers on the Line* have purpose-built instruments. Most other
  chapters embed the Tiling Workbench with one or two controls; pinned chapter
  figures carry `?figure=<id>` into the Workbench
  at `/instruments/tiling-workbench?book=<book>&figure=<id>`.
  Instruments have stable top-level slugs and optional book/figure context.
- Lean generators are compiled through C to WebAssembly and shared by the
  browser, inspection tools and Worker. Supported periodic scenes can use
  Lean-emitted WGSL. See [architecture](ARCHITECTURE.md).
- P2/P3 generation uses a cancellable geometry Worker and fixed world scale.
  Rendering has Canvas, WebGL2 and WebGPU paths; navigation continuity has
  regression coverage, not a universal proof.
- Exact-model theorems do not establish all Float viewport queries, conversions,
  generator pruning, or GPU behavior. Tests and measurements cover bounded
  cases only. Repository code does not establish deployment state.

## How books grow

A book starts from a reader and a question, as set out in the
[Author guide](../.github/agents/Author.agent.md); Lean follows where it fits.
A figure's computed values come from Lean definitions, and a theorem is added
when its statement is the chapter's claim. New subjects go into their own
**Series** and are not added to an existing book.

The table maps the Lean foundations that already exist to the mathematics next
to them. It shows where proofs are close at hand; it is not a list of planned
books.

| Lean 4 foundation (`proofs/`) | Already proved | Next adjacent mathematics | Target series & MSC2020 |
| --- | --- | --- | --- |
| `Periodic/*`, `Core/Transformations` | 11 fixed uniform plane tilings, convex hulls, vertex fans, `D2`/`D4`/`D6`/`C6` point groups, chirality, parametric truncated square | Full 17 wallpaper groups, crystallographic restriction, graph-derived Laves duals; later curved-space reflection groups | **Geometry** (`52C20`, `20H15`, `05C10`, `51M10`) |
| `Algebra/{Zeta8,Zeta10,QuadraticInt}`, `Penrose/*`, `AmmannBeenker/*` | Exact cyclotomic/quadratic rings, whole-plane 4D/5D cut-and-project covers (including singular tie-breaks), P2/P3 seams & `Int64` bounds | Galois duality, Conway empires via internal-space cylinder intersections, Hat/Spectre monotiles reusing `QuadraticInt 3` | **Geometry II** · *Aperiodic Order* (`52C23`, `11R18`, `37B52`) |
| `E8/Lattice`, `Icosians`, `IcosianUnits`, `H4Coxeter`, `CoxeterSplit`, `ElserSloane*` | $E_8$ even/unimodular/self-dual lattice, 240 roots & 6,720 edges, order-30 Coxeter orbits, icosian isometry & 600-cell shells, Elser–Sloane 4D Delone set | 600-cell / 24-cell / 120-cell 4D projections, Cohn–Elkies / Viazovska $E_8$ sphere packing, general $A_n/D_n/E_6/E_7/E_8$ Coxeter projections | **Geometry III** · *$E_8$ & Exceptional Symmetry* (`52C07`, `52C17`, `17B22`, `20F55`, `11R52`, `11H31`, `52B11`) |
| `Periodic/VertexConfig`, `AmmannBeenker/Window`, `Penrose/Window`, `app/src/tilings/draw/gpu/` | Exhaustive vertex incidence, exact $\mathbb{Z}^4$/$\mathbb{Z}^5$ face preimages, portable WGSL/WebGPU pipeline | Generator-owned exact `TilingGraph`, formal CA local rules & blocking words, WebGPU dual-instance criticality, damage-spreading, and Directed Percolation engines | **Differential Equations & Dynamics** (`37B15`, `37B52`, `68Q80`, `05C63`, `82C26`, `03D35`) |
| `Runtime/*`, `Periodic/Wgsl`, `Tools/CheckFloatBoundary.lean` | Float-free exact boundary gate, signed-64-bit bounds, checked native correspondence | Certified exact-to-Float error envelopes, generalized Lean→WGSL codegen proofs | Cross-cutting **proofs** page (`03B35`, `68V20`) |

### Series · Number Theory (`11`)

Published as **Number Theory I · Numbers on the Line**
(`/books/numbers-on-the-line`): where fractions sit on the line, why no
fraction has a next one, and why the diagonal of a unit square is not a
fraction. Each of its five chapters has its own instrument, reading exact
values from a Lean-emitted table. The open work is the first leg of the
[main track](#current-focus): make each figure carry its chapter's argument,
and bring the prose and proof boundary into line with it.

### Series · Geometry (`51`, `52`, `53`)

Published as **Geometry I · Periodic Tilings & Symmetry** (`/books/periodic`),
**Geometry II · Aperiodic Order** (`/books/aperiodic`), and **Geometry III · $E_8$
& Exceptional Symmetry** (`/books/e8`). The following work focuses on the
tiling books; E₈ directions are covered separately below.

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

### Geometry · E₈ and exceptional symmetry (`52C07`, `52C17`, `17B22`, `20F55`, `11R52`, `11H31`, `52B11`)

Published as **Geometry III · $E_8$ & Exceptional Symmetry** (`/books/e8`,
with the live E₈ explorer at `/instruments/e8-explorer?book=e8`), projecting the finite
graph of the eight-dimensional E8 root system onto a Coxeter plane. The subject
is the higher-dimensional root system and its exceptional symmetry; the plane is
a way to view it, not a 2D tiling. This differs from cut-and-project tilings in
the other Geometry books, whose higher-dimensional constructions produce
tilings of the Euclidean plane.

The root graph view remains outside the tiling registry. Exact results
also cover an Elser–Sloane 4D point-set model,
including Delone bounds and an exact decagonal slice. that mathematics-only
generator is separate from the `/instruments/e8-explorer` browser view. The E8 results do not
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

### Series · Differential Equations & Dynamics (`37B15`, `37B52`, `68Q80`, `05C63`, `82C26`, `03D35`, `52C23`)

Not yet published in the UI (no empty stub pages). Planned first volume:
**Cellular Automata on Tilings**, activated only once an exact generator-owned
`TilingGraph` in `proofs/Tessella/Exact/` and the first WebGPU CA instrument
exist. Structured around five mathematical pillars:

1. **Generalizing CAs from groups to tiling spaces (`37B15`, `37B52`, `05C63`):**
   Curtis–Hedlund–Lyndon on $\mathbb{Z}^2$ generalized to bounded-degree
   tiling graphs $\Gamma = (V, E)$ and continuous groupoid-commuting maps on
   the tiling hull $\Omega_T$. Lean target: formal finite-neighborhood local
   rules and invariance for totalistic/outer-totalistic rules across arbitrary
   planar tilings.
2. **Criticality and heterogeneous vertex degrees (`37B15`, `52C23`):**
   Derrida–Pomeau annealed sensitivity $s = 2Kp(1-p)$ with critical threshold
   $s = 1$, comparing uniform $\mathbb{Z}^2$ against Penrose P3 ($\bar{d} = 4$,
   local degrees $\{3, 4, 5, 6, 7\}$) and Ammann–Beenker. WebGPU target:
   interactive degree/sensitivity-map overlay comparing damage propagation at
   matched average degree.
3. **Rigorous dynamical classification (`37B15`, `68Q80`):** Coupled damage
   spreading ($d(t) = |x_t \oplus y_t|$), empirical Derrida plots, Lyapunov
   front velocity, and Kůrka’s four topological classes on Cantor space
   $A^\Gamma$ (equicontinuous, almost equicontinuous with blocking words,
   sensitive, positively expansive). Lean target: constructive proofs of finite
   blocking words ruling out sensitivity/chaos; WebGPU target: coupled
   dual-instance runner with live Derrida curve.
4. **Absorbing-state phase transitions and the Harris–Luck criterion (`82C26`,
   `52C23`):** Probabilistic CAs across Directed Percolation transitions,
   wandering exponent $\omega$, and how hyperuniformity preserves periodic
   critical exponents while shifting $p_c$ and imprinting 5-fold or 8-fold
   front symmetry.
5. **Exact theorems and undecidability (`05C63`, `68Q80`, `03D35`):**
   Moore–Myhill Garden of Eden theorem on amenable graphs and Kari’s 1990
   undecidability of 2D CA reversibility/surjectivity via aperiodic Wang tiles
   (cross-linked via `03D35` / `52C23` to *Tiles that compute* in
   *Aperiodic Order*).

### Future Series · Natural Philosophy

A dedicated **Natural Philosophy**
series would give physical, optical, and material phenomena a permanent home
separate from pure geometry and proof foundations. Its central subject is how
exact geometry, phase behavior, and conservation laws appear in observable
matter, light, apparatus, and measurement.

Candidate volumes include:

- **Atmospheric & Optical Phenomena:** refraction, caustics, halos,
  diffraction, and observer and measurement error as structured geometry.
- **Phases, Boundaries & Matter:** pressure–temperature phase diagrams,
  metastable states, surface layers, and packing regimes.
- **Instruments & Measurement:** sampling, quantization, projection artifacts,
  sensor limits, and the distinction between ideal and experimental models.

### Future Geometry · Curved Space & Modular Geometry (`51M10`, `20F55`)

Not started. Hyperbolic tessellations, Coxeter reflection groups, Apollonian
gaskets, Ford circles and quadratic-integer lattices each need an exact
model and a stated proof scope before a renderer. Hyperbolic rendering must
not reuse Euclidean culling or epsilon assumptions without proof.

### Future Leads · Open Frontiers

Research leads only: Tribonacci/Rauzy windows, Voronoi/Delaunay duals,
Heesch numbers, Hadwiger–Nelson coloring, Kobon triangles, constrained
polyomino tilings, knots and braids, minimal surfaces, rigid origami and
information-theoretic connections. Check primary sources and definitions
before claims; distinguish research leads from product features and security
conclusions. See
[open problems](RESEARCH.md#8-open-problems-in-plane-geometry-and-tiling) and
[research connections](RESEARCH.md#6-research-connections-information-cryptography-and-complexity).

## Instruments

### Tiling Workbench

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

Books have part and chapter routes under `/books/:book`, and
the current figure catalog pins reproducible tiling states for navigation
between a chapter and its instruments. Embedded figures expose declared pattern
controls, reset to their pinned state, and link to the Workbench. Each chapter's
proof boundary links to cited Lean source modules and to `/proofs`. Most authored chapters still
embed the Workbench with one or two controls. The open work is to replace those
embeds, one chapter at a time, with instruments that carry the chapter's
argument, and to write the four upcoming chapters; keep the shared state and
proof boundary explicit as those pages grow.

### Proofs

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
tolerance-based [inspector](../app/src/tilings/generate/inspection.ts) is not a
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
state as the Workbench, so audio and picture cannot disagree.

### Make

Prototype kerf-compensated SVG and 3D-printable meshes on bounded validated
patches. Specify units, shared edges, tolerances, bevels and manufacturing
limits; validate with independent tools.

## Platform operations

Reassess Worker deployment, concurrency/cost limits, internationalization and
DNS/DNSSEC only when needed. A configured prebuild is not evidence that an
actual workspace or deployment has the expected state.

## Guardrails

- Keep transforms and appearance consistent across Canvas, GPU, permalinks,
  SVG and applicable Worker/export paths. Grout reveals background; grid
  follows original edges at screen-constant width. P1 polygons can be concave.
- Review changes incrementally. Do not commit, push, deploy or alter DNS without
  explicit authorization; do not infer production status from local code.
