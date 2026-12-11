# Lean proofs and exact generators

This Lean 4.36 project formalises the geometry behind Tessella's tilings and
builds executable exact generators. Everything here is an **exact-real or
exact-integer model**: it describes the algorithms in
[`client/src/lib/tilings/`](../client/src/lib/tilings), not the shipped
TypeScript itself. Focused TypeScript tests sample the models against the
implementation; they are not equivalence proofs.

## Status

**Proved (exact-real model, every finite subdivision depth)**

- Penrose P2 and P3 substitution: children cover the parent, stay inside it,
  have disjoint interiors, preserve nondegeneracy and signed area.
- The initial P2/P3 wheels are nondegenerate, pairwise disjoint and cover the
  disk of radius `0.9 × radius`; their descendants have no duplicates and no
  overlaps, before and after bounding-box pruning.
- P2: every edge of every half-triangle is shared with a different half or lies
  on the boundary closure, so the half-triangle mesh is edge-to-edge. A half
  with a seam endpoint in the closed `0.9 × radius` disk has exactly one
  same-kind partner, no seam has more than two owners, and the pair survives the
  renderer's pruning rule.
- An exact `ℤ[ζ₁₀]` P2 generator corresponds to the `ℂ` model at every depth,
  its fast merge equals a simple specification, and the closed-disk pairing
  theorem holds for its emitted tiles.
- The exact 3.4.6.4 generator has regular tiles and reversed edge partners in a
  surrounding patch.

**Not proved**

- P3 pairing beyond the first level.
- That the boundary family is exactly the set of unpaired halves.
- Matching rules, the infinite tiling, aperiodicity, P1 substitution and P1
  patch validity.
- Floating-point equivalence, the production seed-sizing calculation, and
  quantised seam keys in the TypeScript merge.
- Any statement about the Float-box-pruned exact generator
  (`generateFloatsPruned`); the exact pairing theorem covers the unpruned one.
- Vertex configurations and plane coverage for 3.4.6.4.

## Headline theorems

CI checks that each depends only on `propext`, `Classical.choice` and
`Quot.sound` (`bash check-headline-axioms.sh`).

| Theorem | Module | Says |
| --- | --- | --- |
| `p2_kept_half_has_exactly_one_retained_partner` | `TessellaProofs/WheelEdges` | With wheel radius `edge · φⁿ`, a `3 · edge` padded box whose corners lie in the closed `0.9 × radius` disk, and a retained half whose bounding box meets the unpadded target: it has one same-kind partner, they are the only two list entries on the seam, both survive pruning, and the list has no duplicates. |
| `generateHalves_correspond` | `TessellaComplex/ExactP2` | The exact `ℤ[ζ₁₀]` halves map through one ring homomorphism to the recursive `ℂ` model, for every depth. |
| `generateTiles_pairs_closed_disk_half` | `TessellaComplex/ExactP2` | For the unpruned exact generator (nonzero integer radius, unrotated wheel), a half with a seam endpoint in the closed `0.9 × radius` disk has exactly one same-kind partner, and `generateTiles` emits that merged pair. |

## Module guide

### Substitution core

- `TessellaProofs/Plane.lean`: points, `lerp`, signed area, squared distance.
- `P2Area.lean`, `P3Area.lean`: signed-area identities for all four P2/P3
  branches, accounting for opposite child orientations.
- `Pruning.lean`: the child rules `p2Children` / `p3Children` as in `penrose.ts`;
  descendants stay inside any box containing their ancestor; the exact-real
  pruning rule retains a child when its bounding box meets the target.
- `Coverage.lean`: coverage of the parent by its children (`0 < t < 1`);
  sibling disjointness for nondegenerate parents; descendants lie inside their
  ancestors; disjoint roots give disjoint descendants; coverage and disjointness
  compose across finite levels; a retained descendant is exactly an unpruned one
  whose final bounding box meets the target (`pruned_descendant_iff`), and a
  partner sharing an exact vertex survives pruning when the visible half lies
  within the halo margin of that vertex. Generic
  seam facts: two triangles on the same side of a shared edge overlap, so
  disjoint ones lie on opposite sides, and a segment has at most two owners.

### The wheels

- `PenroseWheel.lean`: exact trigonometric P2 and P3 wheels; nondegenerate for
  nonzero radius; `1/φ` lies strictly between 0 and 1; seeds and all their
  descendants are pairwise disjoint at every depth.
- `WheelCoverage.lean`: the wheel covers the closed disk of radius
  `0.9 × radius`, so a target box is covered after pruning when its corners lie
  in that disk.
- `WheelMultiplicity.lean`: the generated lists contain no duplicate triangles,
  before and after pruning, so disjointness also rules out duplicate
  occurrences.
- `WheelScale.lean`: exact edge-length relations at every depth. When the
  radius is `edge · φ^depth`, a half whose bounding box meets a valid target and
  an existing same-seam partner both survive pruning with a `2 · edge` halo, so
  the production `3 · edge` halo suffices.
- `WheelAffine.lean`: affine maps commute with interpolation and subdivision,
  so every wheel statement transports across scale and rotation.

### Pairing and edges

- `WheelSeams.lean`: each ideal P2 seed has a unique same-kind seam partner
  (even allowing reversed endpoints), and each first-level P2 and P3 child has
  a partner across the wheel. One-step pairing lemmas hold for every parent
  kind but require disjoint supporting triangles; an abstract counterexample
  shows that paired, nondegenerate parents alone do not make their children
  pair.
- `EdgeInvariant.lean`: the generic typed-edge and boundary invariant, with its
  induction.
- `WheelEdges.lean`: the P2 edge grammar, checked in both directions. At every
  finite depth each edge is shared with a different half or belongs to the
  boundary closure; this discharges the supporting-triangle obligation of the
  P2 one-step lemmas. Boundary edges lie on a seed's outer chord and outside the
  disk of radius `0.9 × radius`, reasoning in squares so a negative radius is
  covered. Consequences are the closed-disk partner theorem, at-most-two owners
  and the renderer-shaped headline above.
- P3 has the first-level results only; its edge grammar is not yet checked.

### Boundary behaviour

- `WheelBoundary.lean`: every descendant vertex stays in the seed's
  circumscribed disk, and any vertex on the circle is inherited from its seed.
  The circle is not the polygonal wheel boundary. Half-plane containment of a
  seed passes to all descendants. Together with `WheelAffine.lean`, the proof
  that a specific second-level P2 half has no distinct same-kind partner holds
  for every positive radius and rotation, which refutes "every half pairs"; it
  is not a rendering defect.

### P1

- `P1Geometry.lean`: exact pentagon, star, boat and diamond outlines have the
  requested squared edge length at every vertex pair, and stars turn in
  opposite directions at every tip and notch. Outline simplicity, substitution,
  pruning and patch validity are not proved.

### Exact integer models

- `TessellaExact/Q3.lean`, `Rhombitrihexagonal.lean`: the 3.4.6.4 generator over
  integer pairs representing `(a + b√3)/2`. Proved: regular edge lengths and
  angles, and a reversed partner for every base-cell edge in the surrounding
  3×3 patch. `TessellaProofs/Q3Real.lean` proves the coordinate map preserves
  arithmetic and is injective into `ℝ`.
- `TessellaExact/Zeta10.lean`: normal-form elements of `ℤ[ζ₁₀]` as four `Int`
  coefficients with executable arithmetic.
- `TessellaComplex/Zeta10.lean`: its `CommRing` structure, a ring homomorphism
  into `ℂ`, and `toComplexHom_injective`.
- `TessellaComplex/P2.lean`, `P2Bridge.lean`: the P2 model over `ℂ` (wheel
  rotations are powers of `ζ₁₀`) and its agreement with the real-coordinate
  model above.
- `TessellaExact/P2.lean`: the executable exact P2 generator. The merge uses
  hash buckets keyed on exact seam data; `mergeHalves_fast_eq_spec` proves it
  returns exactly what the direct scan returns, and the scan remains as the
  specification.
- `TessellaComplex/ExactP2.lean`: the correspondence and pairing theorems above.

## Layout and build

| Directory | Contents |
| --- | --- |
| `TessellaProofs` | Real-number proofs (Mathlib). |
| `TessellaComplex` | `ℂ` model and the exact-to-`ℂ` correspondence (Mathlib). |
| `TessellaExact` | Executable exact models; imports nothing from Mathlib. |
| `TessellaNative` | `@[export]` C entry points over the exact generators; see [`../native`](../native). |
| `TessellaBench` | `bench_native`, a compiled benchmark and checksum tool. |
| `../proofs-wasm` | Lean VIR export and publisher; the only package that depends on Lean VIR. |

From this directory:

```sh
sh get-mathlib-cache.sh   # download prebuilt Mathlib; re-run after adding a Mathlib import
lake build                # all proof libraries
lake build TessellaExact  # only the Mathlib-free library
bash check-headline-axioms.sh
```

## Lean in the browser

`../proofs-wasm` pins Lean VIR v4.36.0 to match this toolchain and exports the
exact generators with `@[vir_export]`. Build and publish:

```sh
cd ../proofs-wasm
lake build TessellaWasmResources
cd ..
node scripts/ensure-lean-assets.mjs
```

The script writes the VIR runtime and package to the gitignored
`generated/lean-vir`. Vite serves them in development and copies them into
production output. The Worker and the interactive renderer do not need them:
TypeScript is the default geometry path and the automatic fallback.

Exports:

- `rhombitrihexagonal`: the exact 3.4.6.4 generator.
- `penroseP2`, `penroseP2Depth0` to `penroseP2Depth3`: unpruned exact P2
  prototypes.
- `penroseP2Pruned`: the production-shaped export used by the backend
  conformance suite. It generates the exact wheel at radius 1 and prunes against
  a box in that unit space; host scale and rotation enter only when exact
  coordinates are converted to floats. Records are
  `[kind, vertexCount, x0, y0, ...]`, with kind `0` for a kite and `1` for a
  dart.

The conformance suite compares it with the TypeScript generator within `10⁻⁹`
of the wheel radius (observed maximum about `2 × 10⁻¹²` on the fixed request),
and the 3.4.6.4 export within `10⁻⁹` (observed about `3 × 10⁻¹⁴`).

### Measurements

`node scripts/bench-generators.mjs` times the same requests three ways: the
TypeScript generators, the exact Lean generators compiled natively
(`cd proofs && lake build bench_native`), and the Lean VIR interpreter. Medians
from the development container (Node 26), not hardware claims. TypeScript time
is generate plus flatten to a `Float64Array`; native Lean and VIR time is
subdivide, merge and float conversion, without the final viewport filter.
Tile size 40, detail 4; viewport sizes are in pixels.

| P2 viewport | retained halves (TS / Lean) | TypeScript | native Lean | Lean VIR |
| --- | ---: | ---: | ---: | ---: |
| 400 × 300 | 974 / 974 | 0.65 ms | 2.0 ms | 65 ms |
| 800 × 600 | 2,270 / 2,270 | 1.1 ms | 4.1 ms | 138 ms |
| 1600 × 1200 | 6,806 / 13,392 | 2.8 ms | 24.7 ms | not run |
| 2400 × 1800 | 13,886 / 27,032 | 5.5 ms | 50.1 ms | not run |
| 3200 × 2400 | 22,946 / 45,520 | 10.1 ms | 84.2 ms | not run |

| 3.4.6.4 viewport | TypeScript | native Lean | Lean VIR |
| --- | ---: | ---: | ---: |
| 800 × 600 | 0.49 ms | 2.1 ms | 47 ms |
| 1920 × 1080 | 1.5 ms | 7.3 ms | 164 ms |
| 3840 × 2160 | 7.5 ms | 26.1 ms | 524 ms |

What the numbers show:

- **Interpretation is the dominant cost.** Lean VIR is about 20 to 35 times
  slower than the same Lean compiled natively, so compiling is the right
  direction. The VIR export rejects depth above 7, so the larger P2 cases are
  not run.
- **Compiled idiomatic Lean is about 3 to 5 times slower than TypeScript** per
  unit of work. Where the retained halves match (rotation 0) the ratio is
  3 to 4. Cases with rotation retain about twice as many halves because the
  adapter prunes against the bounding box of the rotated box; normalised per
  half the ratio is about 4.
- **Native P2 time is split roughly evenly** between subdivision with pruning
  (about 50%), merging (about 25%) and float conversion (about 25%).
- **The merge was quadratic.** Indexing a `List` inside the merge cost 1.4 s at
  45,000 halves; indexing an `Array` brought it to 20 ms. `mergeHalves_eq_list`
  proves the array form equals the list form, so the existing theorems carry
  over.

These numbers are before any speed work on the generators themselves: output is
an `Array Float` (one heap object per coordinate), every child allocates
`Half` and `Zeta10` objects, and pruning converts six exact coordinates to
floats per half. No interactive promotion is implied.
