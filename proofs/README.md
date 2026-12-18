# Lean proofs and exact generators

This Lean 4.37 (`tessella`) project formalizes the mathematics behind Tessella's
interactive books and builds executable generators with exact-integer geometry.
Proofs cover specified exact models and explicitly stated native correspondence;
`Float`-based selection and output are not exact-real computations. Compiled
Lean generators are the runtime source for tile and graph geometry.

All modules use Lean 4's `module` system and built-in Verso docstrings
(`doc.verso = true` in [`lakefile.toml`](lakefile.toml)), with each module
recording its own assurance tier and proof boundary.

## Architecture

The project enforces a strict downward dependency graph:

```text
Tessella.Exact      (Init/Std only — zero Mathlib, zero Float)
      ↑
Tessella.Native     (Init/Std only — zero Mathlib; Float + @[export] FFI)
      ↑
Tessella.Proofs.*   (Mathlib — per-domain proof libraries)
      ↑
Tools/* & Tests/*   (Executables, CI verifiers, lake test driver)
```

| Library / Directory | Role |
| --- | --- |
| `Tessella/Exact/` | Mathlib-free, `Float`-free exact models: `Algebra/` (`QuadraticInt`, `ZPhi`, `Zeta8`, `Zeta10`, `Icosian`), `Tilings/{Periodic,Penrose,AmmannBeenker}`, `Lattices/E8/`, `Polytopes/Cell600.lean`, `NumberLine.lean`, `Brand/{Icosahedron,Marks/*}`, and generated kernel-checked `Certificates/`. |
| `Tessella/Native/` | Mathlib-free `Float` conversions, viewport guards, and `@[export]` C entry points under `Tessella.Native.*`, split into per-domain `Tilings/Entry.lean`, `Lattices/Entry.lean` and `Polytopes/Entry.lean` behind umbrella `Entry.lean`. |
| `Tessella/Proofs/Core/` | Reusable Mathlib foundations: `Algebra/`, `Geometry/{Plane,Polygon,Transformations}`, and `CutAndProject/{WindowTie,Potential}`; plus the number-line theorems in `NumberLine.lean`. |
| `Tessella/Proofs/Tilings/` | `Periodic/`, `Penrose/{P1,Substitution,ExactBridge,CutAndProject}/`, and `AmmannBeenker/`. |
| `Tessella/Proofs/Lattices/` | `Coxeter/{Split,H4}` and `E8/{Lattice,Icosians,IcosianUnits,ElserSloane/*}`. |
| `Tessella/Proofs/Runtime/` | Native correspondence, signed-64-bit bounds, and refusal guards mirroring `Tessella/Native/`. |
| `Tessella/Proofs/Ledger.lean` | Single source of truth listing every audited headline theorem and its assurance tier. |
| `Tools/` | Compiled executables: `CheckFloatBoundary`, `CheckHeadlineAxioms`, `GeneratePeriodicSymmetry`, `EmitLogo`, `EmitMarks`, `EmitNumberLine`, `EmitWgsl`, `EmitHeadlineTheorems`, `ExportSource` (SubVerso), `BenchNative`; and the shared helpers `FloatBoundary` and `BrandSvg`. |
| `Tests/` | `@[test_driver]` suite (`lake test`): `#guard` window tests, negative fixture tests for `CheckFloatBoundary`, and evaluation checks for the number-line definitions. |

## Assurance tiers

- **Exact model:** a theorem about exact, `Float`-free mathematics (`Tessella.Exact` and `Tessella.Proofs.{Core,Tilings,Lattices}`).
- **Runtime correspondence:** a theorem that a shipped native generator or export, including its `Float` guards and limits, equals a stated computation (`Tessella.Proofs.Runtime`).
- **Viewport verified:** no tiling claims this tier—TypeScript planning, `Float` pruning, and GPU/Canvas presentation remain outside Lean and are covered by regression tests rather than formal proofs.

A table emitted from `Tessella.Exact` definitions for a figure (currently
`emit_number_line`) is an evaluation of those definitions, not a theorem, and
has no tier of its own. CI builds and fingerprints the figure-data artifact
from those definitions. Generated browser and runtime build artifacts are not
committed; CI publishes bundles that clones can fetch with
`npm run ensure:lean-artifacts`. Lean source certificates such as the periodic
symmetry witnesses remain committed when the proof build imports them, and
Lean checks their validity on build.

### Summary of proved vs. unproved boundaries

- **Proved (Exact model):**
  - **E8, icosians & Elser–Sloane:** 240 roots, 6,720 nearest-neighbor edges, even/unimodular/self-dual lattice, icosian order isometry & 120-element unit group / 600-cell shells, strict exact Elser–Sloane Delone bounds (separation and covering radius) & sound/complete open-cube query, order-30 Coxeter intertwiner and uniformly discrete decagonal slice.
  - **Periodic tilings:** all eleven fixed uniform models over `ℤ[√2]` and `ℤ[√3]` (regular tiles, distinct reversed-edge partners, whole-plane coverage with pairwise-disjoint interiors, convex hulls, exhaustive cyclic vertex configurations, vertex-transitive affine symmetries, faithful `D2`/`D4`/`D6`/`C6` point groups, affine composition relations, snub-hexagonal chirality); exact-real parametric truncated-square cover across slider `[0, 1]`.
  - **Penrose P2/P3 & P1:** P2/P3 subdivision coverage, sibling/descendant disjointness, 0.9×radius wheel cover, duplicate-free finite descendants, closed-disk unique same-kind seam partners, `ℤ[ζ₁₀]` ↔ `ℂ` correspondence & exact 36° rotation transport; exact 5D cut-and-project whole-plane coverage & disjointness for every shift including singular tie-breaks; exact P1 common edge length & star turn signs.
  - **Ammann–Beenker:** exact 4D cut-and-project acceptance, bounded integer-box enumeration, infinitesimal tie-breaking, and whole-plane tiling by emitted polygons for every shift.
  - **Number line:** a real number has a positive common step with 1 exactly when it is a quotient of positive integers; the midpoint of two distinct rationals lies strictly between them; five regions given by linear inequalities (four corner triangles and a central diamond) cover the closed 2-by-2 square with pairwise-disjoint interiors; on integer vertices the tilted square has four sides of squared length 2 meeting at right angles and doubled area 4, and each triangle has doubled area 1 in both arrangements; under `(p, q) ↦ (p + 2q, p + q)` from `(1, 1)`, `p² − 2q²` alternates between −1 and +1, with an exact error formula and convergence to `√2`; `p² = 2q²` forces `p` and `q` even; no positive integers satisfy `p² = 2q²` and no common step measures both 1 and `√2`, both derived from Mathlib's `irrational_sqrt_two`.
  - **Brand mark:** exact `ℤ[φ]` icosahedron/dodecahedron geometry, golden rectangles, five octahedra, outward normals, and oblique-view face visibility (`9` visible, `2` edge-on, `9` hidden).
- **Proved (Runtime correspondence):**
  - Checked P2/P3 exports match recursive `Float`-box-pruned halves and refuse limit violations; unit-wheel coefficients and `lineMap` intermediates fit signed 64 bits through depth 16.
  - P1 exports render planned tiles with signed-64-bit exact outlines through depth 24.
  - Periodic native guards reject non-finite inputs, bound cell counts to the host limit, and verify signed-64-bit coordinate checks; idealized WGSL quadratic correspondence and hexagonal `i32` safety.
  - Ammann–Beenker multigrid and cut-and-project exports render the exact generated tiles/accepted faces.
- **Not proved:** Penrose matching rules, infinite aperiodicity, P1 substitution/patch validity, `Float` pruning/viewport completeness/output rounding, truncated-square parametric vertex configs or `c < 1e-9` fallback equivalence, WGSL printer/driver behavior, Delone property of raw 2D E8 projections, the lowest-terms parity contradiction for `√2` as a chapter states it, that the rearrangement inequalities describe the emitted triangle data, or any link between the emitted landing table and the common-step theorem.

## Commands

Run from the repository root (or inside `proofs/` without `-d proofs`):

```sh
sh proofs/get-mathlib-cache.sh                   # fetch prebuilt Mathlib
nice -n 10 lake -d proofs build                  # all proof libraries
nice -n 10 lake -d proofs build Tessella.Exact   # Mathlib-free, Float-free core only
nice -n 10 lake -d proofs exe check_headline_axioms # Float/Mathlib boundary + headline-theorem axioms
nice -n 10 lake -d proofs test                   # #guard window tests + boundary negative fixtures
```

To regenerate the periodic symmetry witnesses (independently kernel-checked by
`decide` on build):

```sh
nice -n 10 lake -d proofs exe generate_periodic_symmetry
nice -n 10 lake -d proofs build Tessella.Exact.Tilings.Periodic.Certificates.Symmetry
```

## Browser, WGSL, and source export

- Run `npm run ensure:lean-artifacts -- --all` to fetch current CI bundles or
  build missing artifacts with Lake. A clone without Lean can use this only
  after CI has published bundles for its source revision; see the
  [development guide](../docs/DEVELOPMENT.md#development) for the fetch
  controls and full no-Lean workflow.
- `npm run build:wasm` compiles `Tessella.Native` (starting from `Tessella/Native/Entry.lean`) + [`../native`](../native) to `generated/lean-native/tessella-core.wasm`.
- `npm run build:wgsl` runs `emit_periodic_wgsl` into `generated/lean-wgsl/`.
- `npm run build:logo` runs `emit_tessella_logo` to regenerate `references/brand/tessella-mark*.svg` and app icons.
- From the repository root, run `npm run build:figures` to generate and fingerprint the exact figure data under `generated/figure-data/`.
- `npm run build:ledger` runs `emit_headline_theorems` to serialize the typed entries in `Tessella/Proofs/Ledger.lean` under `generated/lean-ledger/`. The published module list is derived without Lean from the ledger, chapter citations, and proof tiers. `npm run build:lean-source` publishes only those modules, using SubVerso highlights and `tessella_source_export` to preserve hover signatures, Verso docstrings, and tactic goal states in `app/public/lean-source/`.
