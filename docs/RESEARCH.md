# Research notes and ideas

> **Not independently verified.** This file collects research leads,
> explanations and ideas from working notes. Claims, counts, dates and paper
> references here have not been checked against primary sources. Verify them
> before relying on them, and never copy them into the app or into proof
> claims without that check. Established background lives in the
> [learning guide](LEARNING.md); prioritized work lives in the
> [roadmap](ROADMAP.md).

Topic notes too long for this file live under `docs/research/`, for
example the [Gilbreath's conjecture notes](research/gilbreath/README.md).

## Contents

1. [Classification details](#1-classification-details)
2. [Aperiodic Wang tiles: from Berger to Jeandel–Rao](#2-aperiodic-wang-tiles-from-berger-to-jeandelrao)
3. [Animating locked tilings](#3-animating-locked-tilings)
4. [Cellular automata on aperiodic tilings](#4-cellular-automata-on-aperiodic-tilings)
5. [Local-to-global deduction](#5-local-to-global-deduction)
6. [Research connections: information, cryptography and complexity](#6-research-connections-information-cryptography-and-complexity)
7. [Sphere packing, E8 and Cohn–Elkies](#7-sphere-packing-e8-and-cohnelkies)
8. [Open problems in plane geometry and tiling](#8-open-problems-in-plane-geometry-and-tiling)
9. [Formal verification context](#9-formal-verification-context)
10. [Product directions](#10-product-directions)
11. [Order, biology and Kepler](#11-order-biology-and-kepler)

## 1. Classification details

Background on vertex configurations, the 11 uniform tilings, Laves duals,
k-uniform counts and wallpaper groups is in the
[learning guide](LEARNING.md#5-classifying-plane-tilings). Additional
unverified notes:

- Of the 21 ways to arrange regular polygons so their angles sum to `360°`,
  10 cannot be extended over the whole plane as uniform tilings (examples
  given: `5.10.10` and `3.7.42`). The notes also claim that only **14**
  distinct vertex configurations can appear in any edge-to-edge tiling by
  regular polygons, regardless of how many vertex types are mixed. Sources
  differ on this count; check before using it.
- The Laves duals can be derived from the tiling's adjacency graph rather
  than from new hard-coded coordinate generators (see
  [roadmap 2.2](ROADMAP.md#22-derive-duals-and-investigate-morphs)).
- *Outdated:* an earlier note said Tessella was missing rhombitrihexagonal
  `3.4.6.4` and truncated trihexagonal `4.6.12`. All 11 uniform tilings are
  now in the registry.
- **Spectra and wallpaper groups.** Adding higher harmonics
  `n·k₁ + m·k₂` with chosen amplitudes and phases to the fundamental plane
  waves can reportedly sculpt patterns in any of the 17 wallpaper groups
  (see the audio analogy in the
  [learning guide](LEARNING.md#7-order-without-repetition)).
- **Two engines for aperiodic tilings.** *Substitution* (inflation and
  deflation by `φ` for Penrose or `1 + √2` for Ammann–Beenker) maps well to
  parallel GPU compute passes such as
  [`diagnostics/penrose-compute.ts`](../app/src/tilings/draw/gpu/diagnostics/penrose-compute.ts), but
  needs careful deduplication of shared edges and vertices. *Cut-and-project*
  (a slab through `ℤ⁵` or `ℤ⁴` at an irrational angle) explains the sharp
  diffraction peaks and allows local queries of a region without inflating
  from the origin. Bounded query cost is still a research item; see
  [roadmap 3.2](ROADMAP.md#32-cut-and-project-and-phasons).
- **Groups origin.** Évariste Galois introduced groups to study symmetries of
  polynomial roots. That is why the cyclotomic Galois swap in the
  [learning guide](LEARNING.md#6-symmetry-as-group-theory) is a natural tool
  for cut-and-project windows (for 5D Penrose or 6D E8 windows as well).

## 2. Aperiodic Wang tiles: from Berger to Jeandel–Rao

Knuth did not invent a new geometric mechanism; he did a combinatorial
"code-golf pass" on Robert Berger's construction for *The Art of Computer
Programming* (Vol. 1, Section 2.3.4.3, Exercise 5).

- **Berger.** The 1966 undecidability proof for the domino problem used
  **20,426** Wang tiles because it embedded a full Turing machine. Berger's
  1964 PhD thesis stripped out the Turing machine and kept the hierarchical
  skeleton, with **104** tiles. That skeleton forces a self-similar `2 × 2`
  substitution hierarchy: a base layer forces a `2 × 2` checkerboard, and a
  second layer uses edge signals (arrows or labels) to align nested
  `4 × 4`, `8 × 8`, …, `2ᵏ × 2ᵏ` frames on top of it. Because structure
  is forced at every power of 2, no finite translation can map the tiling to
  itself.
- **Knuth (92).** Knuth tightened the state machine, simplifying
  signal-passing rules and removing redundant tile combinations across the
  26 edge colors. That reduced Berger's 104 tiles to **92**.
- **Postscript (86).** It was later found that 6 of Knuth's 92 tiles can
  never appear in a valid tiling of the whole plane, so his construction
  only needs **86**.
- **Robinson (1971).** He abandoned Berger's signal-heavy skeleton and
  redesigned the hierarchy around interlocking crosses and squares,
  producing 56 tiles and then 52.
- **Kari (1996) and Culik.** Kari switched from nested squares to
  arithmetic: tiles that multiply Beatty sequences by `2` and `2/3`. That
  gave **14** tiles; Culik reduced the count to **13**.
- **Jeandel and Rao (2015).** An exhaustive computer-assisted search found
  an **11**-tile set with 4 colors and proved that 10 or fewer tiles are
  impossible.

## 3. Animating locked tilings

Edge-glued rigid polygons are geometrically locked. Compelling tiling
animations find a loophole: they loosen vertices into hinges, deform edges
symmetrically, slide through higher dimensions, or animate structure inside
fixed boundaries. Wolfram MathWorld's polygon, substitution, nonperiodic and
symmetry-based tiling families suggest six techniques. The corresponding
roadmap items are in
[4.2 Kinetic and expanded geometry](ROADMAP.md#42-kinetic-and-expanded-geometry).

1. **Hinged and auxetic motion.** Replacing glued edges with pin joints at
   the vertices gives rigid tiles a degree of freedom. Rotating adjacent
   tiles in opposite directions makes the pattern expand along both axes (an
   *auxetic* mechanism).
   - *Square-to-rhombus opening:* hinged squares rotate apart to reveal
     diamond-shaped voids, then close back into a rotated grid.
   - *Hexagon-to-kagome breathing:* hinged triangles or hexagons pivot into a
     trihexagonal (kagome) star lattice and collapse back.
2. **Continuous shape morphing that stays fully covered.**
   - *Primal-to-dual:* shrink primal tiles while inflating the dual (squares
     to squares, hexagons to triangles, snub square to Cairo pentagons).
   - *Islamic star contact angles:* Hankin's polygons-in-contact method keeps
     a polygon skeleton fixed and sweeps the angle of rays from each edge
     midpoint; stars sharpen, bloom into rosettes and interlace.
   - *Isohedral edge deformation (Escher morphing):* wallpaper symmetries
     pair edges, so animating a Bézier curve on one edge and propagating its
     symmetry-coupled inverse morphs squares or hexagons into interlocking
     organic shapes.
3. **Higher-dimensional phason flips.** Shifting a cut-and-project window
   through the perpendicular dimensions leaves most tiles fixed but triggers
   local flips, for example three rhombs forming a hexagon flipping their
   shared interior vertex. Sweeping the slice sends waves of discrete
   reconfigurations across the plane.
4. **Infinite fractal zoom.** Continuously scale by the inflation factor of
   a substitution tiling (Penrose, pinwheel, chair, Ammann) while fading in
   the next generation of subdivision edges.
5. **In-place permutations and graph dynamics.**
   - *Truchet rotations:* rotating tiles with asymmetric motifs (such as
     quarter-circle arcs) by `90°` or `60°` rewires meandering paths.
   - *Cellular automata and wave fields:* see [section 4](#4-cellular-automata-on-aperiodic-tilings).
   - *2.5D extrusion:* lift tiles along Z or tilt them toward a moving
     cursor.
6. **Hyperbolic drift.** In a Poincaré-disk tiling, animating a Möbius
   transformation glides tiles from the boundary through the center and back,
   preserving every angle.

Color ideas: rotation, movement and color animations, including a
"fiber-optic Christmas tree" color effect.

**Coloring.** John Conway asked whether Penrose tilings can be three-colored
so adjacent tiles differ. Sibley and Wagon (2000) proved rhomb tilings are
three-colorable; Babilon (2001) proved the same for kites and darts. McClure
later found an algorithm that *appears* to three-color kites and darts,
rhombs and pentacles (P1).

## 4. Cellular automata on aperiodic tilings

Any cellular automaton can run on an aperiodic tiling (Penrose,
Ammann–Beenker, Hat or Spectre) by replacing the 2D array with an adjacency
graph: each tile is a node, and its neighbors are tiles sharing an edge or a
vertex. Once the simulation reads only `tileId -> neighborIds`, the same
engine runs on squares, hexagons, Penrose rhombs or Spectre monotiles;
changing models only changes the update function.

**Choosing a neighborhood.**

- *Edge sharing only:* every Penrose P3 rhomb has exactly **4** edge
  neighbors, like a von Neumann neighborhood. Classic `B3/S23` reportedly
  dies out quickly because 4 neighbors is too sparse.
- *Edge and vertex sharing (Moore-like):* P3 vertices have degree 3–7, so a
  rhomb has **8–11** neighbors (9 being most common, per the notes).

**Penrose Life.** Nick Owens and Susan Stepney (2010), *Investigations of Game
of Life Cellular Automata Rules on Penrose Tilings*, tested `B3/S23` and
nearby rules on P3 with the full edge-and-vertex neighborhood:

- Still lifes and oscillators form readily, often anchored on local 5-fold
  "stars" and "suns."
- Gliders exist but reportedly cannot travel forever. They eventually meet a
  vertex configuration that does not match their step pattern and scatter,
  settle or annihilate.
- Varying vertex degree acts like terrain: high-degree regions (10–11
  neighbors) favor overcrowding deaths; low-degree regions act as stable
  pockets.

**Rules that suit aperiodic graphs.**

- *Fractional or density rules:* birth and survival by the fraction of live
  neighbors (for example, birth at 30–40%), normalizing across degree.
- *Larger-than-Life or multi-ring neighborhoods:* count within 2–3 graph hops
  to smooth degree jitter.
- *Continuous and wave automata* (Lenia, reaction-diffusion, Brian's Brain):
  square grids are anisotropic (circular waves distort toward squares or
  octagons). Aperiodic tilings have no global preferred axis, so waves may
  spread more isotropically. This is a hypothesis to measure, not a given.

**Prior work and related ideas.**

- *Quasicrystal physics:* Ising spin models, percolation and quantum walks
  on Penrose and Ammann–Beenker adjacency graphs.
- *Formal CA studies:* extensions to Voronoi meshes, hyperbolic tilings and
  fractional-threshold rules.
- *Langton's Ant and turmites:* on a square grid the ant builds a diagonal
  "highway" after about 10,000 steps; on a Penrose tiling that highway
  cannot exist, giving quasi-repeating loops and drifting patterns.
- *Isotropic reaction-diffusion:* running Gray–Scott on aperiodic or
  irregular dual graphs is a known generative-art trick to avoid grid
  artifacts.

Game of Life is a tempting early experiment; see
[roadmap 2.3](ROADMAP.md#23-coloring-and-simulations).

## 5. Local-to-global deduction

These ideas form a possible chapter arc. It starts with local
indistinguishability and empires (cylinder sets in internal space), then
turns a continued-fraction "knob" across irrational slopes to watch linear
repetitivity break down. It ends by replacing polygonal windows with Rauzy
fractals and empty-set obstructions. The roadmap item is
[3.6 Local-to-global deduction](ROADMAP.md#36-local-to-global-deduction).

1. **Live empires (visualizing the binary search).** In a cut-and-project
   tiling, fixing one tile restricts the acceptance window to a
   sub-polygon. Because the tiling is rigid, that forces tiles at specific
   far-away locations, disconnected from the starting tile. Conway called
   this forced constellation the tile's **empire**. Click a tile to light up
   its empire; click a second to intersect cylinder sets in internal space
   and watch distant tiles snap to certainty. *Question:* what is the minimum
   number and configuration of tiles needed to force a given distant region,
   or a particular Conway worm?
2. **"Find my twin" and continued fractions.** Aperiodic tilings are
   **linearly repetitive**: every patch of radius `r` recurs within distance
   `R(r)`. Growth of `R(r)` depends on the Diophantine approximation of the
   projection slope. `φ = [1; 1, 1, …]` is the "most irrational" number and
   gives the tightest repetition. Slopes with huge partial quotients look
   locally periodic for long stretches and then glitch. That gives a knob
   from "almost periodic" to "maximally aperiodic" whose effect on `R(r)` can
   be watched. Background on the three slope tiers is in the
   [learning guide](LEARNING.md#7-order-without-repetition).
3. **Rauzy fractals.** The search is clean for Penrose and Ammann–Beenker
   because their windows are convex polygons. The **Tribonacci
   substitution** (`a → ab`, `b → ac`, `c → a`) has a **Rauzy fractal**
   window with a boundary of non-integer Hausdorff dimension. *Question:*
   what does local-to-global deduction look like when cylinder sets have
   fractal boundaries, where nearby internal-space points can diverge in
   intricate ways? This is the deepest rabbit hole here.
4. **Empty-set obstructions (minimal illegal patches).** In a valid tiling,
   the intersection of observed cylinder sets is non-empty. Place tiles that
   are locally legal (every vertex figure is valid) until the intersection
   becomes `∅`. Map the smallest patches that are locally valid everywhere
   yet cannot extend to the plane. This is the dual of empires: not "what
   does this patch force?" but "how far must a contradiction travel before
   it hits a wall?"

Empires are probably the most immediately rewarding to compute and show.

**Parameter-space geometry.** In 1D, if both the irrational slope `α` and
offset `b` of the cut line `y = αx + b` are unknown, each observed Long or
Short tile is a linear inequality separating lattice points above and below
the line. A finite patch carves out a **convex polygon in `(α, b)` space**
rather than an interval in the window. As the patch grows, the Long/Short
ratio converges to `α` through its continued fraction and the polygon
shrinks, forcing upcoming tiles whether `α` is `φ`, `π` or any transcendental.

## 6. Research connections: information, cryptography and complexity

**Local indistinguishability and quantum error correction.** The paradox
that every finite patch appears in every tiling (so tilings are *locally
indistinguishable*) maps onto quantum error correction:

- Zhi Li and Latham Boyle (2023/2024), *The Penrose Tiling is a Quantum
  Error-Correcting Code*,
  [arXiv:2311.13040](https://arxiv.org/abs/2311.13040). Treating distinct
  Penrose tilings, superposed over Euclidean orbits, as basis states, local
  indistinguishability and local recoverability satisfy the Knill–Laflamme
  conditions. Finite erasures can be reconstructed without revealing the
  global tiling (logical state). The construction also extends to 1D
  Fibonacci quasicrystals and Ammann–Beenker tilings.
- Josep Batle and Adam Bednorz (July 2026), *Quantum error-correcting codes
  from aperiodic monotiles: the Hat and the Spectre*,
  [arXiv:2607.15326](https://arxiv.org/abs/2607.15326). The notes say it
  extends Li and Boyle to Hat and Spectre, proving strong local
  indistinguishability and unconditional local recoverability for
  nonsingular Hat tilings via a cut-and-project torus parametrization.

**Quasicrystal "one-time pads."** Attempts to use cut-and-project
parameters as a short key for an infinite aperiodic pad:

- Masáková, Patera and Pelantová, *Aperiodic encryption for digital data*
  ([patent CA2316883C](https://patents.google.com/patent/CA2316883C)). A
  stream cipher from 1D cut-and-project quasicrystals, relying on the fact
  that "a finite size fragment of a quasi-crystal does not allow one to
  identify the quasi-crystal." It also explores switching between two
  quasicrystals using a third reference quasicrystal.
- *Quasicrystals in Vernam cipher*,
  [arXiv:2502.10468](https://arxiv.org/abs/2502.10468) (Feb 2025). It
  modifies the Vernam cipher (OTP) with 1D quasicrystal minimal distances as
  the keystream. The key is an irrationality parameter `m`, seed `(a, b)`,
  window `Ω = [c, c + d)` and walk direction. This is a candidate to dissect:
  it shows the trap of global unidentifiability versus local predictability,
  though hiding the slope `τ` and width `d` makes the geometric binary search
  in [section 5](#5-local-to-global-deduction) more interesting.

**Visual cryptography, steganography and physical security.**

- *Penrose tiling for visual secret sharing* (*Multimedia Tools and
  Applications*, 2020) uses Penrose tilings as the substrate for Visual
  Secret Sharing. It splits a secret image into vector shares that reveal it
  only when overlaid, avoiding pixel expansion and rectangular-grid aliasing.
- *Quasicrystal metasurface for dual functionality of holography and
  diffraction generation* (*eLight*, 2024) uses quasicrystal optical
  metasurfaces for simultaneous 3D holograms and sharp non-periodic
  diffraction patterns for anti-counterfeiting.

**Complexity and logic (Wang tiles).** Wang tiles are Turing-complete, so
deciding whether a tile set tiles the plane, or even tiles it periodically,
is undecidable. The notes cite Klinkhamer (2026) on restricted periodic
domino problems. Bounded tiling is NP-complete. Tiling problems appear in
reductions for probabilistically checkable proofs (PCPs) and in
zero-knowledge and complexity barriers. Turning worst-case tiling hardness
into an average-case cryptographic one-way function remains an open gap.

The QECC connection is the deepest pure-math bridge. The 2025 Vernam paper
is a concrete target to break or harden; see
[roadmap 4.5](ROADMAP.md#45-exploratory-mathematics-and-native-graphics).

## 7. Sphere packing, E8 and Cohn–Elkies

These ideas came from a sphere-packing notebook that used Matplotlib plots.
Roadmap items: [3.3 E8 projection explorer](ROADMAP.md#33-e8-projection-explorer),
[3.4 Diffraction and packing](ROADMAP.md#34-diffraction-and-packing) and
[3.5 Cohn–Elkies and Viazovska exploration](ROADMAP.md#35-cohn-elkies-and-viazovska-exploration).

1. **2D circle-packing and Voronoi overlay.** The notebook used the square
   lattice `ℤ²` (density `Δ = π/4`) and hexagonal lattice `A₂`
   (`Δ = π/(2√3)`), with inscribed circles, basis vectors and Voronoi cells.
   *Idea:* a "sphere packing" overlay for `square`, `hexagonal` and the
   Archimedean tilings (non-lattice or multi-radius packings), showing
   inscribed circles, kissing points, basis vectors `v₁, v₂` and live
   density and kissing-number readouts. In Lean, prove the square and
   hexagonal densities from the existing periodic lattice vectors.
2. **E8 Coxeter-plane and 8D projection explorer.** Project the 240 roots
   and 6,720 nearest-neighbor edges onto the Coxeter plane (8 concentric
   30-gons).
   - *Lean:* define the `8 × 8` generator matrix `B_E8` and enumerate the
     roots: 112 integer roots `(±1, ±1, 0⁶)` and 128 half-integer roots
     `(±½)⁸` with even sum. Prove `|det B| = 1` (unimodular), `‖v‖² ∈ 2ℤ`
     (even), `G⁻¹ ∈ ℤ⁸ˣ⁸` (self-dual), kissing number 240, and that roots
     have only 5 distinct pairwise inner products. Emit roots and edges from
     Lean to Wasm/WebGPU like the tiling generators.
   - *Visualization:* render 6,720 edges at interactive rates. Let users tilt
     the projection plane away from the Coxeter plane in 8D and watch the
     rings morph. Highlight rings, filter edges by inner product
     (`u · v = 1` for touching spheres versus orthogonal or antipodal), and
     inspect any root's 8D coordinates on hover.
   - This was recommended as the best first milestone (fits `proofs/` +
     Wasm + WebGPU, needs no heavy Mathlib analysis). The initial `/e8` spike
     now exists.
3. **E8 cut-and-project tilings.** As Penrose tilings come from `ℤ⁵`,
   projecting a slice of E8 onto its Coxeter plane with an acceptance window
   in the orthogonal 6D space could produce quasicrystalline tilings with
   30-fold symmetry. Existing tile rendering, navigation and inspection could
   explore them alongside Penrose P1/P2.
4. **Cohn–Elkies bound and Viazovska's magic function.** Formalizing the full
   modular-form proof is a Mathlib-scale project, so split proof from
   intuition.
   - *Lean:* the lattice Cohn–Elkies theorem. Take a radial `f` with
     `f(0) = f̂(0) = 1`, `f(v) ≤ 0` for `‖v‖ ≥ r₀`, and `f̂(w) ≥ 0`
     everywhere. Prove `covol(Λ) ≥ 1` and `Δ(Λ) ≤ Vₙ(r₀/2)` via Poisson
     summation. Separately check the E8 shell identity `Θ_E8 = E₄`
     (`240 σ₃(k)` vectors of norm `2k`) for `k = 1…6`.
   - *Interactive:* port the evaluators for `a(r)`, `b(r)`, `f(r)` and
     `f̂(r)` (or precomputed high-precision samples) into a Magic Function
     panel. Users could scrub `r` and zoom into the rescaled tail
     `e^(2π(r − √2)) f(r)` to see double zeros touching 0 at `√(2k)`, then
     compare A₂ (2D) and E8 (8D) shell radii.
5. **Rauzy fractals** also appear in
   [section 5](#5-local-to-global-deduction).

**Learning track: E8 → 4D (H₄) → 2D quasicrystals.** Videos supporting the
icosian bridge are listed in the
[learning guide](LEARNING.md#e8-and-higher-dimensional-quasicrystals).

## 8. Open problems in plane geometry and tiling

The "einstein" problem (a single aperiodic monotile) was solved in 2023 by
the Hat and Spectre. Other simple-sounding problems remain open:

- **Heesch's problem.** For a tile that cannot tile the plane, the Heesch
  number is the maximum number of complete coronas (concentric rings of
  copies) that can surround it. The largest known value for a single polygon
  is **6** (Bojan Bašić, 2020). It is unknown whether there is a finite
  upper bound or whether every integer value occurs.
- **Convex aperiodic monotile.** Hat and Spectre are non-convex. It is
  unknown whether a *convex* polygon can tile the plane only aperiodically.
- **Periodic tiling conjecture in low dimensions.** In 2022, Rachel
  Greenfeld and Terence Tao disproved the conjecture that a single tile
  tiling by translations alone must admit a periodic tiling, but only in an
  astronomically high dimension. Whether a translational aperiodic tile
  exists in 3D or 4D (or for disconnected sets in lower dimensions) is open.
- **Hadwiger–Nelson (chromatic number of the plane).** The number of colors
  needed so that no two points at distance 1 share a color was long known to
  be 4–7. In 2018, Aubrey de Grey raised the lower bound to **5**, leaving
  5, 6 or 7.
- **Kobon's triangle problem.** The maximum number of non-overlapping
  triangles formed by `n` lines is known up to `n = 9` and some higher
  values. For `n = 10`, the best known configuration has 25 and the upper
  bound is 26.
- **Constrained square, rectangle and polyomino tilings.** Examples include
  whether every `n × n` square for `n ≥ 22` can be tiled by integer-sided
  squares using at most two of any size, and characterizing which polyominoes
  tile a rectangle.

See [roadmap 4.5](ROADMAP.md#45-exploratory-mathematics-and-native-graphics).

## 9. Formal verification context

**Riemann Hypothesis in Lean (reported, unverified).** As of December 2026,
the notes report the following. Check current primary sources before
repeating any of it.

- *Release (Nov 20, 2026):* Levent Alpöge (an Anthropic researcher and
  Harvard junior fellow) released a Lean 4 archive, developed with Claude,
  originally about 17 million lines across 175,187 files. It proves the
  Riemann Hypothesis and the Generalized Riemann Hypothesis.
- *Verification (Nov 21–26, 2026):* the Lean FRO and the Mathlib Initiative
  reportedly confirmed that it compiles cleanly, passes independent checkers
  and proves Mathlib's vetted `RiemannHypothesis` statement without
  redefinitions, announcing "full confidence." By Nov 26, Andrew Sutherland
  had reportedly verified a 300,000-line "readable" version and a 76,000-line
  "compact" version.
- *Pending:* there was no peer-reviewed human-readable paper yet. Early
  AI-assisted analyses suggest the proof transports ideas from the Weil
  conjectures to the integers via theta lifts and Riesz-weighted
  remainders. On Dec 4, the Clay Mathematics Institute reportedly noted that
  turning it into the human understanding required for the Millennium Prize
  will be arduous.

**Early Lean suggestions for Tessella.** An early discussion proposed
Lean 4 with Mathlib to turn sampled checks into certainty. It suggested
exact fields (`ℚ(√5)`, `ℚ(ζ₁₀)`, `ℚ(ζ₈)`) instead of floats, Mathlib's
Euclidean geometry (`EuclideanSpace ℝ (Fin 2)`, angles and rigid motions),
and induction over substitution steps. Proposed targets and their current
homes:

1. P1 matching and substitution rules with marked edges: still open, see
   [roadmap 1.3](ROADMAP.md#13-strengthen-aperiodic-generators).
2. Robinson triangle merging into kites, darts and rhombi (P2/P3): the
   exact substitution properties are proved under stated hypotheses; see
   [proofs/README.md](../proofs/README.md#status).
3. Truncated-square continuity for `t ∈ [0, 1]`, from a square grid to
   regular `4.8.8`: the exact family and renderer cell are covered; see
   [roadmap 1.1](ROADMAP.md#11-prove-periodic-plane-tilings).
4. Ammann–Beenker multigrid duality: the multigrid selection still needs
   certification; see [roadmap 1.3](ROADMAP.md#13-strengthen-aperiodic-generators).

*Superseded:* that discussion advised keeping Lean out of the runtime bundle
and using it only as a separate spec/CI check. Tessella now intentionally
compiles exact Lean generators to WebAssembly (see
[architecture](ARCHITECTURE.md)). The README no longer describes the project
only as "sampled checks."

## 10. Product directions

An early discussion identified three strengths (the WebGPU pipeline, the
topological inspector and the Lean proofs) and three directions:

- **Make tilings behave:** make the adjacency graph a first-class runtime
  layer. That unlocks Laves duals and morphing, phason flips, and graph
  automata without new coordinate math (roadmap Tier 2).
- **Make tilings prove themselves:** proof-carrying geometry. Formally verify
  inflation rules, vertex-angle sums and edge matching, then show verified
  invariants in the inspector (roadmap 0.2 and Tier 1).
- **Make tilings leave the screen:** extend SVG export to kerf-compensated
  laser-cut files and 3D-printable STL tiles with bevels, tolerances and
  interlocking notches for puzzles, inlays or wall panels (roadmap 4.3).

## 11. Order, biology and Kepler

**Five-fold symmetry and plants.** Periodic tilings and ordinary crystals
cannot have 5-fold symmetry, so people mostly see 5- and 10-fold radial
patterns in flowers. Penrose "stars" and "suns" therefore read as botanical.
Plants also use `φ`: sunflowers, pinecones and daisies place each new seed at
the golden angle (about `137.5° = 360°/φ²`). Because `φ` is the "most
irrational" number, seeds never line up into radial spokes, much as `φ` keeps
Penrose tilings from becoming periodic. Counting spirals on a sunflower gives
consecutive Fibonacci numbers (21 and 34, or 34 and 55). Phyllotaxis is a
radial packing, not a planar tiling, but both exploit `φ`'s refusal to
resonate with simple fractions.

**Kepler's likely reaction to a quasicrystal (speculative).** A
millimeter-scale metallic dodecahedron (such as Ho–Mg–Zn) would have touched
several of Kepler's obsessions:

- *Snowflakes.* In *De Nive Sexangula* (1611), he asked why snowflakes
  have 6 corners and never 5. He guessed that inanimate matter stacks like
  cannonballs (4- and 6-fold), reserving 5-fold symmetry for living things
  with a "formative soul." A lifeless metal with pentagonal facets would
  challenge that boundary.
- *Harmonices Mundi* (1619). His pentagon–decagon–star "Aa" tiling seemed to
  grow without repeating cleanly; a decagonal prism quasicrystal resembles
  that drawing.
- *Two great treasures.* He called the golden ratio one of geometry's two
  treasures (with the Pythagorean theorem) and tried to build the solar
  system from Platonic solids, including the dodecahedron.
- *Sphere packing.* Having studied cannonball packing, he would ask how the
  atoms pack. The answer, a 3D slice of a periodic 6D lattice, might have
  broken his brain, or sent him looking for musical ratios of a 6D crystal.

**What quasicrystals changed.** Order and repetition are not the same thing.
Crystals are now defined by diffraction, not by repeating unit cells.
Higher-dimensional geometry describes real matter: phason defects behave like
ripples through extra internal dimensions. Global coherence can arise from
local interactions and annealing without a repeating template. There is a
whole category of structure between periodic crystal and random glass that
was long assumed impossible.
