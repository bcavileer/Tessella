# Lean experiments

This isolated Lean 4.36 project combines exact geometry proofs with a Lean VIR
experiment that exports a proved generator for JavaScript hosts.

## Current results

`TessellaProofs/P3Area.lean` models the acute-triangle branch of the P3
Robinson-triangle subdivision in `client/src/lib/tilings/penrose.ts`.
For arbitrary real vertices and any real interpolation parameter, it proves
that the sum of the children's signed areas equals the parent's signed area.
The parameter is symbolic, so the identity applies to the ideal exact-real
golden-ratio parameter as well as other interpolation values. It and
`TessellaProofs/P2Area.lean` also prove signed-area identities for the other
three P2/P3 branches, accounting for opposite child orientations.

`TessellaProofs/Coverage.lean` proves that every point of a parent triangle
belongs to at least one child for all four branches, when `0 < t < 1`. It also
proves that this property composes through any finite number of subdivisions.
For a nondegenerate parent, it also proves pairwise disjoint interiors for
the children in each P2/P3 branch. For both modeled substitutions, every
descendant's interior lies inside its ancestor's interior. Consequently,
descendants of any two triangles with disjoint interiors remain disjoint at
arbitrary finite depths. This can be combined with the branch results for
descendants of different sibling triangles. P2 and P3 also have finite-level
disjointness theorems for distinct descendants of one nondegenerate root.
Nondegeneracy is preserved at every subdivision for `0 < t < 1`.
They extend across a set of roots assuming those roots are nondegenerate and
have pairwise disjoint interiors. These general theorems alone do not prove
initial-wheel disjointness, whole-patch validity, or matching rules. In
particular, the within-root theorem alone compares distinct triangle values,
not distinct occurrences of the same triangle value. A separate seam lemma proves
interior disjointness for two triangles sharing an edge when their third
vertices lie on opposite sides; it does not establish that the generated
halves actually pair this way.

`TessellaProofs/PenroseWheel.lean` models the individual P2 and P3 wheel
triangles using exact real trigonometry and proves each is nondegenerate for
a nonzero radius, including P3's alternating vertex order and both P2 sides.
It proves the exact inverse golden ratio lies strictly between zero and one,
and applies finite-level disjointness to descendants of each wheel triangle.
For each exact-real wheel, all distinct seed sectors have disjoint interiors,
as do their descendants at arbitrary depths. At any one depth, distinct
triangle values descended from the wheel have disjoint interiors, including
those descended from the same seed.

`TessellaProofs/WheelMultiplicity.lean` constructs finite lists of modeled
wheel descendants and proves they contain no duplicate triangle values, both
before and after bounding-box pruning. Together with the disjointness theorem,
this rules out duplicate occurrences as well as overlap between distinct
triangles in the exact-real model.

`TessellaProofs/WheelSeams.lean` proves each ideal P2 seed has a unique
distinct same-kind partner with the same seam (even allowing reversed endpoint
order), for nonzero radius. For each adjacent P2 seed pair, it proves the
opposite-side and equal-adjacent-edge properties of the merged kite. It also
proves that each first-level P2 child has a unique distinct same-kind seam
partner across the wheel, even allowing reversed endpoints, and proves
conditional one-step pairing lemmas for both P2 parent kinds.
For P2, the all-edge invariant in `WheelEdges.lean` now discharges the
supporting-edge obligation at every finite depth. The conditional lemmas remain
useful local facts and are still the description of the one-step mechanism.
An abstract counterexample shows that paired, nondegenerate parents alone do
not ensure their children pair within those two parents; it is not a
counterexample to the P2 wheel. The module also proves each P3 first-level
child has a same-kind seam partner in a neighboring seed, including across the
closing seam; for nonzero radius and
an interior split, that distinct partner is unique across the first-level
wheel, even allowing reversed seam endpoints. Conditional one-step P3
pairing lemmas cover both parent kinds and specify the required disjoint
supporting triangles. They do not prove those supports exist at every depth.

For either wheel at any finite depth, a half whose bounding box intersects the
target and an already-existing same-seam partner survive modeled pruning with
a conservative halo of `2 * seed radius`. Combined with first-level pairing,
it proves both halves survive at that level.

`TessellaProofs/WheelScale.lean` proves the exact P2 and P3 edge-length
relationships for each subdivision and every finite wheel depth. When the seed
radius is exactly `edge * goldenRatio ^ depth`, a half whose bounding box
intersects a valid target and an already-existing same-seam partner survive
modeled pruning with a `2 * edge` halo; the production-sized `3 * edge` halo
therefore also suffices for that pair. At the first subdivision level, the
unique partner's existence and survival under the `3 * edge` halo are proved
without assuming the partner in advance, for positive `edge`. These results
use exact-real geometry and concern intersection of the half's bounding box,
not merely the merged tile's bounding box. It does not itself establish partner
existence; `WheelEdges.lean` now supplies that P2 existence result at every
finite depth under the closed-disk interior condition. P3 partner existence at
arbitrary depth, floating-point correspondence, and correctness of quantized
seam keys remain open.

`TessellaProofs/WheelBoundary.lean` proves that every vertex of each P2 and P3
wheel descendant remains in the seed's circumscribed disk at every finite
depth, and any descendant vertex on the circle is inherited from its own seed
triangle. Strict interpolation between distinct disk points lies inside the
circle. For P2 true-kind descendants after at least one subdivision, the `b`
seam endpoint is strictly inside the circle; consequently an unordered
same-kind seam partner of a true triangle whose `c` endpoint is on the circle
must have the same endpoint order. The circle is not the polygonal wheel
boundary.

For either substitution, a seed triangle's containment in a closed
half-plane is preserved by all its descendants. For a true-kind P2
descendant whose `c` seam endpoint lies on the seed circle, the module proves
that a same-depth, same-kind seam partner must be the same triangle if the
seam line supports all wheel seeds. This conditional result applies in either
line orientation. For the ideal P2 wheel with radius 1 and rotation 0, the
module proves that a specific second-level half has its seam on a supporting
outer edge and has no distinct same-kind seam partner in the finite wheel,
even with reversed seam endpoints. This refutes unconditional pairing for
every finite-wheel half; it does not establish a visible rendering defect or
prove that interior halves pair.

`TessellaProofs/WheelAffine.lean` proves that generic affine point maps commute
with interpolation and with P2/P3 subdivision, and that every finite P2 or P3
descendant of a wheel transforms with scale and rotation. As a direct
application, the second-level P2 unmatched-boundary-half theorem holds for
every positive radius and every rotation, rather than only for the unit example.

`TessellaProofs/EdgeInvariant.lean` factors the generic typed-edge and boundary
invariant used by wheel substitutions. `TessellaProofs/WheelEdges.lean`
verifies the P2 edge grammar in both directions and proves that every edge at
every finite wheel depth is either shared with a different triangle or belongs
to the inductively defined boundary closure. Thus the P2 half-triangle mesh is
edge-to-edge at every finite depth, with ordinary finite-patch boundary
exceptions.

Every P2 boundary edge is proved to lie on a seed's outer chord segment, and
both endpoints are outside the open disk of radius `0.9 * radius`, including
for negative signed radius by reasoning in squares. Consequently, a seam
endpoint in the closed `0.9 * radius` disk has a distinct same-kind partner.
For nondegenerate, pairwise interior-disjoint triangles, any seam segment has
at most two owners. The P2 renderer-shaped result combines these facts: with
seed radius `edge * goldenRatio ^ n`, positive `edge`, a `3 * edge` padded box
whose four corners are in the closed seed disk, and a retained half whose
bounding box meets the unpadded target, that half and one distinct same-kind
partner are the only two list values on the seam and both survive pruning.
The retained list is proved duplicate-free.

These P2 results are exact-real finite-patch statements. They do not prove that
the inductive boundary family is exactly the set of all unpaired halves. P3
all-depth pairing, matching rules, an infinite tiling, aperiodicity,
floating-point wheel generation and quantized seam-key correctness remain
open. The renderer theorem uses the modeled closed-disk and box hypotheses;
it does not verify the production seed-sizing calculation or quantization.

`TessellaProofs/WheelCoverage.lean` proves that each ideal wheel covers the
closed disk of radius `0.9 * radius` for any positive seed radius and rotation.
At any finite subdivision depth, every point in that disk and the target box
is covered by a retained descendant. It also proves that an axis-aligned box
lies in a disk when its four corners do, and consequently that the entire
target box is covered after pruning when those corners meet the radius bound.
These exact-real results do not prove the production seed-sizing calculation
or floating-point wheel generation agrees exactly.

`TessellaProofs/P1Geometry.lean` models the exact-real pentagon, star, boat,
and diamond outlines. For any center and rotation, it proves that every
consecutive pair of vertices in each closed outline has the requested squared
edge length. For positive star size, it also proves opposite signed turns at
every tip and notch, including the closure. These results do not prove
outline simplicity, P1 substitution, pruning, filtering, or patch validity,
nor do they establish floating-point equivalence.

`TessellaProofs/Pruning.lean` models the P2/P3 child vertices and proves that
all descendants stay within any axis-aligned box containing their ancestor.
Thus, if that box is disjoint from a target box, no descendant triangle meets
the target. The exact-real model now also constructs each child's bounding box
and retains it when that box intersects the target, matching the shape of the
TypeScript pruning rule. For either substitution and any finite depth, every
point in both a root triangle and the target remains covered by a retained
descendant. Every retained descendant is also an unpruned descendant. These
results are conditional on seed coverage and do not establish floating-point
equivalence. For a valid target box and any positive subdivision depth, a
modeled P2/P3 descendant survives early pruning if and only if it is an
unpruned descendant whose final bounding box intersects that target. This
assumes the exact interpolation parameter is between zero and one inclusive.
A conditional theorem proves that a partner sharing an exact vertex survives
pruning at every depth if the visible half's vertices lie within the halo
margin of that vertex. The stronger wheel-specific bound and its remaining
assumptions are described above.

Focused TypeScript tests sample the modeled P1 outlines and P2/P3 child order
and vertices against the implemented formulas. They are not equivalence proofs.

## Layout

- `TessellaProofs` holds proofs over the real numbers and uses Mathlib.
  `TessellaProofs/Plane.lean` has the shared point and area definitions.
- `TessellaComplex` is the isolated `ℂ`/Mathlib P2 foundation and the exact
  generator's ring-homomorphism proof layer.
- `TessellaExact` is for exact integer models. It imports nothing from
  Mathlib, so it builds without compiling Mathlib.
- `TessellaWasm` exports the exact 3.4.6.4 generator as Lean IR for the Lean VIR
  WebAssembly interpreter.

## Build

From this directory, run:

```sh
sh get-mathlib-cache.sh   # download prebuilt Mathlib; re-run after adding a Mathlib import
lake build                # default proof libraries
lake build TessellaExact  # only the Mathlib-free library
lake build TessellaWasmResources
```

## Lean-to-WebAssembly experiment

`TessellaExact/Q3.lean` and `TessellaExact/Rhombitrihexagonal.lean` define the
exact 3.4.6.4 generator. Coordinates use integer pairs representing
`(a + b * sqrt 3) / 2`. The exact library proves regular edge lengths and
angles, and that every base-cell edge has a reversed partner in the adjacent
cells.

`TessellaProofs/Q3Real.lean` proves that the exact coordinate mapping preserves
arithmetic and is injective as real numbers. Selected algebraic steps use
`grind`; finite coordinate checks use kernel-checked simplification and
`decide`.

`TessellaWasm/Generator.lean` exports that same generator to Lean VIR. The
project pins Lean VIR v4.36.0, matching this Lean toolchain. Publish the runtime,
program and manifest assets with:

```sh
node ../scripts/ensure-lean-assets.mjs
```

The script publishes the VIR runtime and IR package under the gitignored
`generated/lean-vir` directory. Vite serves those files in development and
copies them into production output; Cloudflare Workers bundle a static runtime
module and package bytes from the same generated directory.

## Exact P2 / `ℂ` foundation experiment

`TessellaComplex` is an isolated Mathlib-facing experiment. `P2.lean` models
Robinson triangles directly over `ℂ`, where wheel rotations are multiplication
by powers of the primitive tenth root `ζ₁₀`. It includes the P2 substitution
branches, adjacent and closing wheel seam facts, and a proof that every branch
agrees with the legacy coordinate model.

`TessellaExact/Zeta10.lean` represents normal-form elements of `ℤ[ζ₁₀]` with
four `Int` coefficients and executable add, multiply and power operations.
`TessellaComplex/Zeta10.lean` proves that representation's `CommRing` laws and
defines one `Zeta10 →+* ℂ` ring homomorphism. `TessellaExact/P2.lean` then
generates and exactly merges finite P2 wheels. The headline
`generateHalves_correspond` theorem proves, for every finite depth, that the
executable halves map through that single homomorphism to the recursive
`ℂ` P2 model.

`TessellaWasm/Generator.penroseP2` exports a bounded `radius × depth` exact P2
prototype through Lean VIR. A focused test compares its depth-2 output with
the TypeScript generator. Counts and all vertex sets match within
`10⁻¹²` on the tested fixed wheel.

The initial performance result is inconclusive: the prototype merge is cubic.
On the development container's Node VIR runtime, repeated parameterized calls
took approximately:

| depth | VIR | TypeScript |
| --- | ---: | ---: |
| 0 | 0.6–1.2 ms | 0.01–0.08 ms |
| 1 | 3.3–4.1 ms | 0.03–0.20 ms |
| 2 | 44–51 ms | 0.08–0.16 ms |
| 3 | 708–727 ms | 0.20–0.45 ms |

These are local development-container measurements, not hardware claims. The
exact/Complex design is proved and correct for the tested finite patch, but
the benchmark is not yet fair: its merge scans and indexes every seam list for
every half. The result therefore does not decide whether the exact Lean/VIR
path is viable. A linear or `n log n` merge, fixed affine split, hoisted float
constants, and production-shaped pruning are required before drawing a
performance conclusion.

The exact geometry layer remains useful as a correctness oracle and export
experiment. Remaining work for that narrower use includes stronger Float
boundary theorems, host-format tests, and deciding whether constant/precomputed
or offline generation can make the runtime economically useful. No interactive promotion is implied.

This experiment proves regular edge lengths and angles, reverse edge partners
in a surrounding exact patch, and the exact coordinate interpretation. It does
not yet prove the vertex configuration or complete coverage of the plane.
