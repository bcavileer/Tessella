# Tessella

Tessella is an interactive mathematics publication and computational workbench built on formally verified geometry.

The goal is a single, extensible system where exact algebraic mathematics—machine-checked in Lean 4—flows directly into real-time GPU visualizations, guided chapters, dynamical simulations, sound, and physical fabrication.

---

## Series & Books

Tessella uses a four-layer editorial hierarchy (**Series → Book → Part → Chapter**) overlaid with a non-exclusive **MSC2020** subject graph (anchored by [references/MSC_2020.csv](references/MSC_2020.csv)). Books can carry **instruments**, interactive pages built from shared components:

* **Series & Books** group cohesive mathematical works inside permanent, MSC2020-based branches; only branches with published books appear in the catalog.
* **MSC2020 tags** connect cross-disciplinary topics (such as cyclotomic fields, quasicrystals, undecidability, and formalized proofs) across Series without forcing a rigid 5th folder layer.
* **Instruments** have stable top-level routes and may be linked from multiple books.

### Series

* **Number Theory**
  * **Number Theory I · Numbers on the Line** (`/books/numbers-on-the-line`) — Fractions on the number line and exact positions, such as √2, that are not fractions.
* **Geometry**
  * **Geometry I · Periodic Tilings & Symmetry** (`/books/periodic`) — Lattices, regular and semiregular tilings, vertex configurations, chirality, wallpaper groups, and proof foundations.
  * **Geometry II · Aperiodic Order** (`/books/aperiodic`) — Penrose P1–P3 ($\mathbb{Z}^5 \to \mathbb{R}^2$), Ammann–Beenker ($\mathbb{Z}^4 \to \mathbb{R}^2$), cut-and-project windows, phason flips, quasicrystals, Wang tiles, and future aperiodic monotiles (Hat / Spectre).
  * **Geometry III · $E_8$ & Exceptional Symmetry** (`/books/e8`) — The $E_8$ root lattice, icosian quaternion order, 600-cell ($H_4$), Coxeter plane projections, and Elser–Sloane 4D model sets.
* **Foundations, Logic & Verification**
  * **Foundations, Logic & Verification I · Proof & Verification** (`/books/proof-and-verification`) — Proof checkers, exact mathematical models, program correspondence, and machine-checked proof in mathematics.
* **Differential Equations & Dynamics** *(Planned — see [Roadmap](docs/ROADMAP.md))*\
  Cellular automata on periodic and aperiodic tiling graphs: groupoid CAs on tiling hulls, Derrida–Pomeau criticality on heterogeneous degrees, Kůrka topological dynamics & blocking words, absorbing-state phase transitions (Harris–Luck), and Garden of Eden / Kari undecidability.
Further branches and the full macro-Series map are documented in the [roadmap](docs/ROADMAP.md).

### Instruments

* **Tiling Workbench** (`/instruments/tiling-workbench`): real-time rendering of every tiling in the library with continuous parameter controls, such as sliding the orthogonal acceptance window $E_\perp$ to drive phason flips. Chapter figures open in it with their settings.
* **$E_8$ explorer** (`/instruments/e8-explorer`): the 240 root vectors projected onto the Coxeter plane.
* **600-cell sections** (`/instruments/600-cell-sections`): a three-dimensional section rotated through the four-dimensional 600-cell.
* **Proofs** (`/proofs`): searchable ledger of headline theorems, grouped by module and linked to the highlighted declarations.

Planned, not yet built: cellular automata and physics on periodic and aperiodic graphs ($\mathbb{Z}^5$-lifted Penrose gliders, Ammann-bar channels, 240-neighbor $E_8$ density rules, reaction–diffusion, Laplacian eigenmodes), aperiodic walks and vertex-star harmonies routed to WebAudio and MIDI, and export of verified geometry to SVG, CAD and STL with kerf compensation and edge-matching keys.

---

## Architecture

Tessella enforces a strict separation between pure mathematics, executable runtime code, and presentation:

1. **Exact Math & Proofs (`proofs/Tessella/Exact`, `proofs/Tessella/Proofs`)**\
   Exact algebraic definitions in `Tessella.Exact`, kept `Float`-free and Mathlib-free by a CI gate, and Lean 4 proofs in `Tessella.Proofs.*`, whose headline theorems are audited in `Tessella/Proofs/Ledger.lean` to depend only on the standard axioms.
2. **Native / Wasm Runtime (`proofs/Tessella/Native`)**\
   Executable viewport generators and floating-point adapters compiled from Lean to WebAssembly.
3. **Lifted Graph & Geometry Layer**\
   Geometry crossing into the browser is designed to carry higher-dimensional preimages ($\mathbb{Z}^5$, $\mathbb{Z}^4$, $E_8$, $\mathbb{Z}[\phi]$), adjacency lists, and vertex-star metadata—not just flat 2D polygons.
4. **GPU Rendering & Compute (`app/src/tilings/draw/gpu`)**\
   WebGPU rendering and compute shaders with clean WebGL2 and 2D Canvas fallbacks.

### Proof tiers

Every proof claim belongs to one of two tiers:

* **Exact model:** a Lean theorem about exact, `Float`-free geometry—for example, that the periodic families and the Penrose and Ammann–Beenker cut-and-project tilings cover the whole plane with disjoint interiors.
* **Runtime correspondence:** a Lean theorem that a shipped generator's output equals a stated computation—for example, `penroseP2Checked_eq_renderPruned`: when inputs pass validation and every subdivision level stays within the size limit, the native P2 export renders the recursive `Float`-box-pruned halves. It does not say that those halves cover the viewport.

Lean is used where it directly powers the geometry and lessons—covers and disjoint interiors of the exact models, symmetry generators, group relations, vertex transitivity, chirality, and acceptance-window validity—without stalling on maximality or full classification theorems unless a feature needs them. The [proof status](proofs/README.md#assurance-tiers) labels each result by tier.

---

## Reference Docs

* [Proofs & Verification Boundary](proofs/README.md)
* [Architecture](docs/ARCHITECTURE.md)
* [Development & Build](docs/DEVELOPMENT.md)
* [Roadmap](docs/ROADMAP.md)
* [Cockpit](docs/COCKPIT.md) *(proposal — a research harness, not built)*

## License

The software, written content, and branding in this repository are licensed under the [MIT License](LICENSE). The exception is [references/MSC_2020.csv](references/MSC_2020.csv) and the official MSC2020 subject text taken from it. That text is the [Mathematics Subject Classification 2020](https://msc2020.org/), © Mathematical Reviews and zbMATH Open, licensed [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).
