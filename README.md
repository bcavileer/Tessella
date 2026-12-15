# Tessella

Tessella is an interactive mathematics publication and computational workbench built on formally verified geometry.

The goal is a single, extensible system where exact algebraic mathematics—machine-checked in Lean 4—flows directly into real-time GPU visualizations, guided chapters, dynamical simulations, sound, and physical fabrication.

---

## Books × Lenses

Tessella is organized along two axes so it can expand across branches of mathematics without turning into a cluttered utility:

* **Books** are mathematical worlds, each with its own verified Lean core, visual identity, and chapters.
* **Lenses** are shared interaction modes that plug into any book.

### Books

* **Book I · The Euclidean Plane**\
  Periodic tilings, wallpaper symmetry groups, chirality, vertex transitivity, and the leap to aperiodicity: Penrose P1/P2/P3 ($\mathbb{Z}^5 \to \mathbb{R}^2$), Ammann–Beenker ($\mathbb{Z}^4 \to \mathbb{R}^2$), and aperiodic monotiles (Hat / Spectre).
* **Book II · Higher Dimensions & Exceptional Symmetry**\
  The 600-cell ($H_4$), 24-cell ($F_4 / D_4$), $E_8$ root system, and Elser–Sloane 4D quasicrystals. Real-time 4D $SO(4)$ double rotations, Hopf fibrations, interactive 3D hyperplane cross-sections, and Coxeter plane projections.
* **Book III · Curved Space & Modular Geometry**\
  Hyperbolic tessellations ($\mathbb{H}^2$, $\mathbb{H}^3$), Coxeter reflection groups, Apollonian gaskets, $SL_2(\mathbb{Z})$ and Ford circles, and quadratic-integer prime lattices.
* **Book IV+ · Open Frontiers**\
  Rauzy fractals, Voronoi/Delaunay duals, knots and braids, triply periodic minimal surfaces, and rigid origami.

### Lenses

* **Explore (GPU):** Real-time 2D and 3D WebGPU rendering with continuous parameter controls (such as sliding the orthogonal acceptance window $E_\perp$ to drive phason flips, or rotating in 4D).
* **Chapters (Notebook):** Guided reading structured as **Book → Part → Chapter → Figure**, pairing live interactive figures with historical field notes and optional exercises.
* **Proof Scope:** Transparent **Proved / Open** blocks showing exactly what Lean 4 guarantees and what is left unproved or out of scope.
* **Dynamics (CA & Physics):** Cellular automata on periodic and aperiodic graphs ($\mathbb{Z}^5$-lifted Penrose gliders, Ammann-bar channels, 240-neighbor $E_8$ density rules), phason-coupled dynamics, reaction–diffusion, and Laplacian eigenmodes.
* **Listen (WebMIDI):** Aperiodic walks, vertex-star harmonies, and phason dynamics routed to external synthesizers and WebAudio.
* **Make (Fabrication):** Export verified geometry to SVG, CAD, and STL with kerf compensation and edge-matching keys for laser cutting and 3D printing.

---

## Architecture

Tessella enforces a strict separation between pure mathematics, executable runtime code, and presentation:

1. **Exact Math & Proofs (`proofs/TessellaExact`, `proofs/TessellaProofs`)**\
   Exact algebraic definitions in `TessellaExact`, kept `Float`-free by a CI gate, and Lean 4 proofs in `TessellaProofs`, whose headline theorems are checked to depend only on the standard axioms.
2. **Native / Wasm Runtime (`proofs/TessellaNative`)**\
   Executable viewport generators and floating-point adapters compiled from Lean to WebAssembly.
3. **Lifted Graph & Geometry Layer**\
   Geometry crossing into the browser is designed to carry higher-dimensional preimages ($\mathbb{Z}^5$, $\mathbb{Z}^4$, $E_8$, $\mathbb{Z}[\phi]$), adjacency lists, and vertex-star metadata—not just flat 2D polygons.
4. **GPU Rendering & Compute (`client/src/lib/gpu`)**\
   WebGPU rendering and compute shaders with clean WebGL2 and 2D Canvas fallbacks.

### Pragmatic Proof Scope

Every proof claim belongs to one of three tiers:

* **Exact model:** a Lean theorem about exact, `Float`-free geometry—for example, that the periodic families and the Penrose and Ammann–Beenker cut-and-project tilings cover the whole plane with disjoint interiors.
* **Runtime correspondence:** a Lean theorem that a shipped generator's output equals a stated computation—for example, `penroseP2Checked_eq_renderPruned`: when inputs pass validation and every subdivision level stays within the size limit, the native P2 export renders the recursive `Float`-box-pruned halves. It does not say that those halves cover the viewport.
* **Viewport verified:** a proof that the patch on screen is a complete, gap-free and overlap-free cover of the viewport. No tiling has this yet: the TypeScript planner's depth, rotation and seed choices and the `Float` pruning are outside Lean, and tests only sample it.

Lean is used where it directly powers the geometry and lessons—covers and disjoint interiors of the exact models, symmetry generators, group relations, vertex transitivity, chirality, and acceptance-window validity—without stalling on maximality or full classification theorems unless a feature needs them. The [proof status](proofs/README.md#status) labels each result by tier.

---

## Reference Docs

* [Proofs & Verification Boundary](proofs/README.md)
* [Architecture](docs/ARCHITECTURE.md)
* [Development & Build](docs/DEVELOPMENT.md)
* [Roadmap](docs/ROADMAP.md)
