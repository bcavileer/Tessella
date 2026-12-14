# Lean proofs and exact generators

This Lean 4.37 project formalises the geometry behind Tessella's tilings and
builds executable generators with exact-integer geometry. Proofs cover
specified exact models and explicitly stated native correspondence; Float-based
selection and output are not exact-real computations. The compiled Lean
generators are the runtime source for tile geometry. Focused tests sample their
native output and check geometry invariants; they are regression tests, not
proofs of global tiling validity or floating-point accuracy.

## Status

**Proved (exact models and native correspondence)**

- The doubled-integer E8 root list is the complete norm-2 shell of the same
  real lattice proved even and self-dual, with Gram determinant 1. Its 240
  roots are distinct; its 6,720 edges are exactly the unordered nearest-root
  pairs and contain no duplicates. The Coxeter product permutes the roots,
  and the seed orbit and its indices have length 30 without repetition.
  Numerical projection and the native payload are tested, not Lean proofs of
  GPU or floating-point behavior.
- The integral icosian order has exactly 120 norm-one elements, forming a
  group faithfully represented by unit quaternions. An explicit integral
  basis gives an isometry to the real E8 lattice, and its 240 roots correspond
  bijectively to the unit 600-cell and its `φ`-scaled copy. The E8 form is
  `(1 - 1/√5)‖q‖² + (1 + 1/√5)‖σ(q)‖²`, not the unweighted trace. The
  normalized physical shells have radii `1` and `φ`; in the orthogonal
  Euclidean embedding their radii are `√(1 - 1/√5)` and
  `φ√(1 - 1/√5)`. This is a finite root-shell result, not a proof of an
  Elser–Sloane Delone point set or a polygon tiling.
- A strict exact acceptance predicate uses Galois-conjugated unit normals; it
  agrees with the real half-space window, whose conjugated normals are an
  orthogonal coordinate swap of the unit 600-cell. The window is bounded and
  contains zero at positive radius. Accepted icosians are preserved by left and
  right unit multiplication, quaternion conjugation, and `φ`-scaling (the
  latter is an inclusion, not an equality). At every positive normalized
  inradius `R`, the projected accepted icosians form a verified non-periodic
  quasicrystalline Delone point set: separation is at least `1/(4R)` and an
  explicit covering radius is `12φ^(2(max(0, ceil(8/R)) + 1))`. Every nonzero
  icosian has weighted E8 squared norm at least `2`; the integral product
  of physical and internal squared norms sharpens the separation estimate.
  The finite open-cube query is sound and complete via a derived bound on
  all eight integer basis coefficients. Its brute-force bound is conservative;
  the checked entry point rejects an oversized search before allocation.
  The fixed E8 Coxeter element and its cube do not preserve this icosian
  splitting. An explicit integral E8 isometry, kernel-checked on all 240
  roots, conjugates it to the `φ`-linear icosian Coxeter element `x ↦ a x b`
  of exact order 30. The cube of that element is left multiplication by an
  order-10 unit `u` with `u² = φu - 1`. The exact orthogonal projection onto
  the plane through `1` and `u` (coefficients in `ℚ(√5)`) commutes with this
  rotation. Its image of every root therefore turns by the decagonal rotation
  under the fixed Coxeter cube. The in-plane slice of the point set is
  closed under the decagonal rotation and `φ`-inflation, and uniformly discrete.
  Relative denseness of the slice, any Delone property of the raw 2D
  projection, and any polygon tiling are not claimed.
- Penrose P2 and P3 substitution: children cover the parent, stay inside it,
  have disjoint interiors, preserve nondegeneracy and signed area.
- The initial P2/P3 wheels are nondegenerate, pairwise disjoint and cover the
  disk of radius `0.9 × radius`; their descendants have no duplicates and no
  overlaps, before and after bounding-box pruning.
- P2 and P3: every edge of every half-triangle is shared with a different half
  or lies on the boundary closure, so both half-triangle meshes are edge-to-edge
  at every finite depth. A half with a seam endpoint in the closed
  `0.9 × radius` disk has exactly one same-kind partner, no seam has more than
  two owners, and for P2 the pair survives the renderer's pruning rule.
- An exact `ℤ[ζ₁₀]` P2 generator (using carrier-polymorphic `Half P` and `Kind`)
  corresponds to the `ℂ` model at every depth, its fast merge equals a simple
  specification, and the closed-disk pairing theorem holds natively over `ℂ`
  for all 36° rotation steps `k`, with opposite-sidedness transported to emitted
  quads.
- For the unit P2 and P3 wheels with rotation steps 0–9, all coefficients in the
  Float-box-pruned rotated generators are bounded by `7^depth`. Through depth 16
  they fit in signed 64 bits, as do the intermediate additions and subtractions
  in each `lineMap` subdivision.
- For inputs accepted by the native P2 entry point (`UInt32` `rotationSteps` and
  `depth`), its subdivision loop agrees with the recursive pruned generator
  until the half-count limit is exceeded. The signed-64-bit coefficient and
  intermediate bounds additionally require depth at most 16; the runtime allows
  depth 48 and uses arbitrary-precision integers. The checked export rejects
  limit violations rather than treating them as empty patches.
- All 11 uniform periodic tilings (`4⁴`, `4.8.8` over `ℤ[√2]`; `3⁶`, `6³`,
  `3.6.3.6`, `3³.4²`, `3.12²`, `3².4.3.4`, `3⁴.6`, `3.4.6.4`, and `4.6.12`
  over `ℤ[√3]`) have proved regular tiles and distinct reversed edge partners
  across every cell `(i, j) ∈ ℤ × ℤ` of their stated infinite lattices.
- Every base-cell vertex in the exact `4.6.12` specification has exactly one
  square, one hexagon and one dodecagon corner. Coordinate bounds prove that
  any coincident base-cell corner lies in the enumerated 3×3 cell window, so
  this incidence result is exhaustive for those representatives.
- Any point map preserves those indexed edge-partner equalities; isometries
  also preserve edge lengths and interior dot products. Invertible real affine
  maps are injective and scale oriented triangle area by their determinant.
  An explicit affine map sends an equilateral triangle to any triangle with
  nonzero base and height.
- Homeomorphisms preserve whole-plane coverage and pairwise disjoint interiors
  when applied to a family of regions. This transports existing properties; it
  does not establish them for any periodic specification.
- All eleven fixed exact uniform tilings cover the plane with pairwise-disjoint
  interiors. For each, a kernel-checked finite subdivision covers the
  fundamental parallelogram, a separating edge from either tile handles
  nearby pairs, and support bounds exclude farther offsets. The hexagonal
  proof checks the exchanged lattice basis and reindexes the result back to
  the original basis.
- Their half-plane regions equal the convex hulls of their exact vertex lists.
  A generic discrete sign-change lemma finds a triangle in the fan from any
  point in the region; `convexCCW` places every vertex in the region, and
  convexity gives the reverse inclusion. Thus the tiling theorems apply to
  the vertex polygons, not only to auxiliary regions.
- All eleven fixed models have exhaustive cyclic vertex configurations and
  are vertex-transitive under geometric symmetries of their infinite polygon
  families. Exact affine certificates induce bijections of all tile indices
  and preserve actual vertex sets and convex hulls. Their generated symmetry
  subgroups include every lattice translation and act faithfully on the plane.
- Faithful finite point-group representations are proved with every group
  element lifted to a certified geometric tiling symmetry: `D4` for square,
  truncated square and snub square; `D2` for elongated triangular; `D6` for
  the six remaining nonchiral models; and `C6` for snub hexagonal. Full
  multiplication tables and faithfulness are checked, not inferred from counts.
  The snub-square glide has no fixed point and squares to translation by
  the sum of its lattice generators. The elongated-triangular lattice is
  centered rectangular; the point-group result alone does not identify `pmm`.
  Every pair of certified affine motions composes to another certified motion
  followed by an integer lattice translation. These are geometric affine
  composition relations, not merely relations between linear matrices.
- Every geometric symmetry of the snub-hexagonal polygon family has a rotation
  as its linear part. The proof recovers polygon vertices as extreme points,
  forces preservation of hexagons and their center lattice, then excludes all
  six possible reflected hexagons by exact coefficient arithmetic.
  This is geometric chirality, not absence of reflection search certificates.
  Exhaustiveness of the generated symmetry subgroups and full wallpaper-group
  classification are not claimed.
- The exact-real truncated-square model has distinct indexed reversed-edge
  partners for every cell; for `0 < c < a/2`, its polygons have strict turns
  and positive signed area. At the regular cut, its base vertices and lattice
  offsets agree with the exact 4.8.8 specification. At zero cut its octagon
  repeats the square corners and its diamond collapses to a point. The
  parameterized vertex polygons cover the plane with pairwise-disjoint
  interiors for every `0 < c < a/2`. The exact renderer cell is proved for
  every slider value in `[0, 1]`: the nonzero cut is proper even at `s = 1`,
  while `s = 0` is proved as the ordinary square tiling. The half-plane
  regions used in the proof are equal to the exact renderer vertex polygons,
  in the same order and with the same coordinates.
- The periodic generator checks its Float inputs and lattice window, enforces
  the positive cell limit supplied by its host, and checks exact integer
  coordinates before fixed-width conversion. The guard proofs establish the
  cell-count bound relative to that parameter, rejected non-finite inputs,
  checked lattice-window corners, and the meaning of the integer-range checks.
- Ammann–Beenker dual tiles over `ℤ[ζ₈]` (`Φ₈(X) = X⁴ + 1`) have four unit
  edges and strictly positive signed area. Every tile in a successful native
  Ammann–Beenker export, for either construction, is passed to the renderer
  as such an exact tile. For cut-and-project, the exact acceptance test
  agrees with the projected open four-cube away from window boundaries;
  slider shifts avoid the boundary, and the tie-break is stable on any
  finite set. Every accepted base falls within the searched coordinate
  candidates, and every accepted base in an integer query box has the
  corresponding loop indices. A successful bounded generation emits exactly
  the accepted faces in its integer query box, and the native export renders
  those generated tiles. For nonsingular shifts, the four-corner face test is
  equivalent to membership in the open complementary-generator parallelogram.
  For every exact shift, including singular tie-break cases, the convex hulls
  of the exact renderer vertices of all accepted faces cover the plane with
  pairwise-disjoint topological interiors. Generated tiles inherit interior
  disjointness. An accepted base sufficiently close to a
  viewport also lies in the ideal real-arithmetic padded query; this does not
  establish the accuracy of the executable Float query.
  The P1 deflation factor maps to `φ⁻²` in `ℂ`; each exact outline sent to the
  native renderer has the common nonzero P1 edge length. The explicit checked
  P1 coefficient bound implies signed-64-bit safety before Float conversion;
  every vertex in a successful native export passes that check, and both level
  scale sequences satisfy it through depth 24. The centers and outline vertices
  on any modeled P1 substitution path also fit signed 64 bits through depth 24,
  including when candidate flags are changed. The executable generator's
  returned centers and exact outline vertices, including those passed to a
  successful native export, satisfy these bounds.

**Not proved**

- That the boundary family is exactly the set of unpaired halves.
- Matching rules, the infinite aperiodic tiling, aperiodicity, P1 substitution
  and P1 patch validity.
- Floating-point equivalence, the production seed-sizing calculation, and
  quantised seam-key equivalence in the runtime Lean merge.
- Pairing or coverage guarantees for the Float-box-pruned exact generator
  (`generateFloatsPruned`); the exact pairing theorem covers the unpruned one.
- Equivalence of a fixed-width implementation to the exact `Int` one.
- Vertex configurations for the parametric truncated-square family. All
  eleven fixed exact uniform models now have complete cyclic configurations
  at every vertex of their infinite real-plane polygon families.
- Coverage or non-overlap after noninvertible transforms. Homeomorphisms
  preserve both properties of the proved polygon families; rigid motions and
  nonzero uniform scalings also commute with their vertex convex hulls.
- Equivalence of the exact-real truncation model to the runtime Float
  implementation: it switches to square cells for `c < 1e-9`, not just at
  `c = 0`; Float translations and the parametric vertex configuration are
  also not proved.
- Formal viewport coverage or floating-point accuracy of the periodic native
  generator's lattice window and output; conformance is tested, not proved.
- Correctness of the multigrid Ammann–Beenker Float grid selection, ambiguity
  margin, viewport pruning, emitted Float coordinates, or global coverage and
  non-overlap. The near-integer check is a conservative heuristic, not a
  certified error bound. Small viewports near world-coordinate magnitude
  `1e9` can be refused even where cut-and-project succeeds. These refusals
  surface as generator-limit errors; no automatic fallback is applied.
- Cut-and-project Float viewport-query completeness is not proved. The
  integer-box theorem does not establish that the Float-computed box contains
  every required face. Float output accuracy is also unproved.
- P1 substitution correctness, the collision predicate and bucket lookup,
  Float pruning or emitted Float accuracy. The signed-64-bit coordinate bounds
  do not prove that every intermediate of the arbitrary-precision collision or
  bucket calculations fits signed 64 bits.

The cut-and-project plane-tiling proof minimizes a coercive piecewise-affine
multigrid potential, then reaches a two-line intersection without increasing
it. Arbitrarily small nonsingular pushes and finite-set tie-break stability
extend coverage to singular exact shifts. This exact result does not establish
Float viewport completeness or Float output accuracy.

The separate 5D Penrose cut-and-project mathematical tiling proof is complete.
`TessellaExact/PenroseWindow.lean` retains all five lattice coordinates and
provides quadratic facet comparisons, a sum-zero infinitesimal tie-break and
resource-capped integer-box enumeration. In `TessellaProofs/Penrose/`,
`Window.lean`, `Geometry.lean`, `Tie.lean` and `Push.lean` prove
exact integer-box membership, the diagonal kernel
of page projection, reconstruction from page and internal coordinates,
the four-layer restriction for classic zero-sum shifts, finite tie-break
stability, arbitrarily small constructive pushes avoiding all exact facet
boundaries. `Cube.lean` identifies the twenty-facet window with the
hidden projection of the open five-cube, using Helly's theorem on the page
plane's five two-sided slabs. `FaceDomain.lean` identifies four strict
corner tests with the open complementary 3D parallelepiped;
`Disjoint.lean` proves disjoint page interiors for every exact shift.
`Potential.lean` reuses the Ammann–Beenker one-dimensional potential
and proves five-grid coercivity. `WindowCover.lean` moves a global minimizer
to two grid lines, excludes triple concurrence with constructive
`sqrt(2)/(N+1)` pushes, and transfers coverage to every exact shift using a
uniform finite bound from a compact coordinate family.
`Polygon.lean` proves unit edges, 36/72-degree acute dot products,
positive signed area, and equality of the actual emitted vertex convex hulls
and their mathematical closed faces. Its
`accepted_faces_polygons_tile_plane` proves whole-plane coverage and
pairwise-disjoint topological interiors, including singular tie-break shifts;
generated polygons inherit interior disjointness. The shared affine-square
polygon bridge and first-grid-line selection are reused from Ammann–Beenker.
`WindowTests.lean` compares four bounded queries against independent
3D cross-product window enumeration and checks resource limits. The four-layer
theorem is a restriction on accepted vertex layers, not a separate
classification of every slice polygon. Equivalence to substitution P3,
matching rules, aperiodicity and Float viewport completeness remain unproved.
There is no new Wasm or browser entry point.

The P1 native geometry tests independently check prototile shapes, sampled
coverage and edge matching in several viewports. They also compare the tiles
retained for a viewport with those retained using a larger pruning box, including
boxes whose edges coincide with or lie close to a tile vertex. These finite
checks do not establish coverage, non-overlap or pruning accuracy for all
inputs.

## Headline theorems

CI checks that each depends only on `propext`, `Classical.choice` and
`Quot.sound` (`bash check-headline-axioms.sh`). The same command builds and
checks every Exact module, rejecting imports of `TessellaNative` and transitive
dependencies on `Float`, `Float32`, or `FloatArray`. Run the boundary check
alone with `bash check-exact-float-boundary.sh` and its fixtures with
`bash test-exact-float-boundary.sh`.

| Theorem | Module | Says |
| --- | --- | --- |
| `root_iff`, `roots_count`, `roots_nodup` | `TessellaExact/E8`, `E8Roots` | The exact doubled root list is the complete parity-constrained norm-8 shell, with 240 distinct entries. |
| `edge_mem_iff_nearest`, `edges_count`, `edges_nodup` | `TessellaExact/E8Edges` | The 6,720 distinct unordered index pairs are exactly the nearest root pairs. |
| `coxeter_permutes_roots`, `coxeterOrbit_valid`, `coxeterOrbitIndices_valid` | `TessellaExact/E8Coxeter`, `E8Roots` | The Coxeter action permutes the root list and the seed orbit has 30 distinct roots and valid, distinct indices. |
| `real_root_shell`, `even_lattice`, `unimodular`, `self_dual` | `TessellaProofs/E8/Lattice` | The real lattice is even, self-dual and has determinant-one physical Gram matrix, and its norm-2 shell is exactly the executable roots. |
| `lattice_isometry`, `orthogonalEmbedding_dot`, `root_shell_iff`, `root_map_injective` | `TessellaProofs/E8/Icosians`, `TessellaProofs/E8/IcosianUnits` | The explicitly based icosian order is isometric to E8 with the weighted form, and its root shell bijects with the two 600-cell shells. |
| `mem_units_iff_norm_one`, `units_closed`, `unit_group_card`, `unit_quaternion_injective`, `euclidean_shell_radii` | `TessellaProofs/E8/IcosianUnits` | The 120 listed norm-one icosians form a faithfully represented unit-quaternion group, and the actual orthogonal projection has the stated squared radii. |
| `p2_kept_half_has_exactly_one_retained_partner` | `TessellaProofs/Penrose/WheelEdges` | With wheel radius `edge · φⁿ`, a `2 · edge` inner box whose corners lie in the closed `0.9 × radius` disk, a `3 · edge` padded box, and a retained half whose bounding box meets the unpadded target: it has one same-kind partner, they are the only two list entries on the seam, both survive pruning, and the list has no duplicates. |
| `p3_wheel_interior_disk_has_unique_partner` | `TessellaProofs/Penrose/P3WheelEdges` | At every finite depth `n`, any P3 half with a seam endpoint in the closed `0.9 × radius` disk has a unique distinct same-kind seam partner. |
| `generateHalves_correspond` | `TessellaProofs/Penrose/ExactP2` | The exact `ℤ[ζ₁₀]` halves map through one ring homomorphism to the recursive `ℂ` model, for every depth. |
| `generateTiles_pairs_closed_disk_half` | `TessellaProofs/Penrose/ExactP2` | For the unpruned exact generator (nonzero integer radius), a half with a seam endpoint in the closed `0.9 × radius` disk in `ℂ` has a unique same-kind partner on the opposite side of the seam, and `generateTiles` emits that merged pair. |
| `generateTilesRotated_pairs_closed_disk_half` | `TessellaProofs/Penrose/ExactP2` | Extends `generateTiles_pairs_closed_disk_half` to every exact 36° rotation step `k`. |
| `generateHalves_correspond` | `TessellaProofs/Penrose/ExactP3` | The exact `ℤ[ζ₁₀]` P3 halves map through `z ↦ exp(-iπ/10) · toComplexHom z` to the trigonometric P3 wheel levels at `rotation = 0`, for every depth. |
| `generateTiles_pairs_closed_disk_half` | `TessellaProofs/Penrose/ExactP3` | For the unpruned exact P3 generator (nonzero integer radius), a half with a seam endpoint in the closed `0.9 × radius` disk in `ℂ` has a unique same-kind partner, and `generateTiles` emits that merged rhombus. |
| `generateTilesRotated_pairs_closed_disk_half` | `TessellaProofs/Penrose/ExactP3` | Extends `ExactP3.generateTiles_pairs_closed_disk_half` to every exact 36° rotation step `k`. |
| `native_halves_int64_safe` | `TessellaProofs/Runtime/P2Bounds` | Unit-wheel P2 coefficients in the Float-box-pruned rotated generator fit in signed 64 bits through depth 16, for rotation steps 0–9 and any pruning box. |
| `native_subdivision_intermediates_safe` | `TessellaProofs/Runtime/P2Bounds` | Every intermediate in the next P2 `lineMap` subdivision fits in signed 64 bits at depths below 16, under the same conditions. |
| `native_p3_halves_int64_safe` | `TessellaProofs/Runtime/P3Bounds` | Unit-wheel P3 coefficients in the Float-box-pruned rotated generator fit in signed 64 bits through depth 16, for rotation steps 0–9 and any pruning box. |
| `native_p3_subdivision_intermediates_safe` | `TessellaProofs/Runtime/P3Bounds` | Every intermediate in the next P3 `lineMap` subdivision fits in signed 64 bits at depths below 16, under the same conditions. |
| `penroseP2Floats_eq_renderPruned`, `penroseP2Checked_eq_renderPruned` | `TessellaProofs/Runtime/P2` | If native input validation passes and no subdivision level exceeds the size limit, the checked export renders the recursive pruned halves. |
| `penroseP2Floats_eq_renderPruned_int64_safe` | `TessellaProofs/Runtime/P2` | Composes the correspondence with signed-64-bit coefficient and `lineMap` intermediate guarantees, assuming depth at most 16. |
| `penroseP2Floats_eq_empty_of_limit`, `penroseP2Checked_eq_none_of_limit` | `TessellaProofs/Runtime/P2` | If a valid request exceeds the size limit, the checked export refuses it and the legacy FloatArray wrapper returns an empty array. |
| `penroseP3Floats_eq_renderPruned`, `penroseP3Checked_eq_renderPruned` | `TessellaProofs/Runtime/P3` | If native P3 input validation passes and no subdivision level exceeds the size limit, the checked export renders the recursive pruned P3 halves. |
| `penroseP3Floats_eq_renderPruned_int64_safe` | `TessellaProofs/Runtime/P3` | Composes the correspondence with signed-64-bit coefficient and `lineMap` intermediate guarantees, assuming depth at most 16. |
| `penroseP3Floats_eq_empty_of_limit`, `penroseP3Checked_eq_none_of_limit` | `TessellaProofs/Runtime/P3` | If a valid request exceeds the size limit, the checked export refuses it and the legacy FloatArray wrapper returns an empty array. |
| `rejects_nonfinite_inputs`, `fitsInt64_sound`, `pointFitsInt64_sound`, `native_window_count_le` | `TessellaProofs/Runtime/Periodic` | Non-finite inputs are refused; successful integer checks imply signed-64-bit bounds; a returned lattice window respects the cell cap. |
| `safeWindowIndex_sound`, `boundsWindowFloat_corners_safe` | `TessellaNative/PeriodicLattice` | When a window is returned, every expanded viewport corner in lattice coordinates passed the finite and magnitude checks applied before conversion. |
| `rhombitrihexagonal_infinite_lattice_edge_partners` | `TessellaExact/Rhombitrihexagonal` | Every edge of every tile in every cell `(i, j) ∈ ℤ × ℤ` of the infinite 3.4.6.4 lattice has a distinct reversed-edge partner. |
| `truncatedTrihexagonal_infinite_lattice_edge_partners` | `TessellaExact/PeriodicTilings` | Every edge of every tile in every cell `(i, j) ∈ ℤ × ℤ` of the exact 4.6.12 lattice has a distinct reversed-edge partner. |
| `truncatedTrihexagonal_base_vertex_configuration` | `TessellaExact/PeriodicTilings` | Every base-cell vertex has one square, hexagon and dodecagon corner; coordinate bounds prove the 3×3 incidence window exhaustive. |
| `<spec>_vertex_fan_check` | `TessellaExact/PeriodicVertexConfig` | For all eleven fixed models, kernel-checked fans contain every candidate exactly once, pair adjacent rays, have positive turns and exactly one half-plane wrap, and match the cyclic Archimedean tuple up to rotation/reversal. The two distinct triangle/square arrangements are also checked to reject each other's tuples. |
| `candidateCell_eq`, `mem_incidentCorners_iff` | `TessellaProofs/Periodic/VertexConfig` | Two independent integer coefficient rows uniquely recover any incident corner's cell. The finite candidate list is exhaustive in the infinite lattice, without a guessed search radius. |
| `<spec>_vertex_configuration`, `<spec>_real_vertex_configuration` | `TessellaProofs/Periodic/VertexConfig` | All eleven configurations lift by translation to every actual tile vertex. Injective quadratic embeddings transfer incidence to the real plane, preserving adjacent rays, positive Euclidean turns and the single-wrap condition. |
| `<spec>_symmetry_certificates`, `<spec>_vertex_orbit_check` | `TessellaExact/PeriodicSymmetryCertificates` | Explicit affine motions and tile permutations are independently kernel-checked. Integer division only proposes candidates; certification compares exact numerators. |
| `SpecSymmetry.vertexSet_image`, `SpecSymmetry.polygon_image`, `<spec>_vertex_transitive` | `TessellaProofs/Periodic/Symmetry` | Checked Euclidean affine isometries act bijectively on the actual infinite polygon family. Every pair of tiling vertices is related by such a symmetry for all eleven models. |
| `generatedSymmetryGroup_preserves_polygons`, `generatedSymmetryRepresentation_injective` | `TessellaProofs/Periodic/Symmetry` | The subgroup generated by certified motions and every lattice translation preserves the polygon family and acts faithfully on the plane. No exhaustive symmetry-group classification is asserted. |
| `<spec>_point_group_action`, `linearRepresentation_injective` | `TessellaProofs/Periodic/PointGroup` | Faithful `D4`, `D6`, `D2`, and `C6` representations with all elements lifted to checked affine tiling symmetries. Kernel-checked multiplication tables establish group relations, including faithfulness. |
| `<spec>_composition_relations_check`, `<spec>_affine_composition_relations` | `TessellaExact/PeriodicSymmetryCertificates`, `TessellaProofs/Periodic/PointGroup` | Every pair of affine representatives composes to a representative followed by an integer lattice translation. Exact cross-multiplied offset checks prove the equality at every real-plane point, retaining the affine information lost by point groups. |
| `snubSquareGlide_squared`, `snubSquareGlide_no_fixed_point`, `elongatedTriangular_centered_rectangular_basis` | `TessellaProofs/Periodic/PointGroup` | A genuine glide squares to translation by `U + V`; the elongated-triangular basis satisfies `2V = U + W` with rectangular `U,W`, correcting the proposed primitive-rectangular `pmm` claim. |
| `snubHexagonal_symmetry_linear_rotation`, `snubHexagonal_chiral` | `TessellaProofs/Periodic/Chirality` | Arbitrary geometric polygon-family symmetries preserve hexagon centers and have rotational linear parts. All orientation-reversing complex isometries are excluded under standard axioms. |
| `truncatedTrihexagonal_cell_cover_check`, `truncatedTrihexagonal_window_separated_check`, `truncatedTrihexagonal_strip_bounded_check`, `truncatedTrihexagonal_convex_ccw_check` | `TessellaExact/PeriodicTilings` | Kernel-checked finite-cell coverage, nearby-pair separation, far-offset bounds, and strict convex counterclockwise vertex lists for the exact `4.6.12` specification. |
| `mapped_infinite_edge_partners` | `TessellaProofs/Core/Transformations` | Applying any point map to the embedded periodic vertices preserves their distinct-index reversed-edge partners; it does not prove nondegeneracy or coverage. |
| `homeomorph_image_preserves_coverage`, `homeomorph_image_preserves_interior_disjointness` | `TessellaProofs/Core/Transformations` | A homeomorphism transports coverage and pairwise interior-disjointness of a region family; the base-family properties remain hypotheses. |
| `homeomorph_preserves_tiles_plane`, `euclideanIsometry_preserves_tiles_plane` | `TessellaProofs/Core/Transformations` | Transport both tiling properties between homeomorphic spaces; Euclidean motions use the complex metric and the complex/real-plane coordinate homeomorphism, not the default product metric. These apply to all eleven proved periodic families. |
| `affineIsometry_preserves_polygon_tiling`, `euclideanAffineIsometry_preserves_polygon_tiling`, `scaleHomeomorph_preserves_polygon_tiling` | `TessellaProofs/Core/Transformations` | Rigid motions and nonzero uniform scalings preserve tilings by convex hulls of the transformed vertices, including the real-coordinate families of all eleven periodic models. Arbitrary homeomorphisms need not preserve convexity or regularity. |
| `scale_normSq_sub`, `scale_edge_dot` | `TessellaProofs/Core/Transformations` | Uniform scaling multiplies both squared edge lengths and edge dot products by the square of its factor; nonzero scaling therefore preserves angles, not edge lengths. |
| `fundamentalCell_partition_lifts` | `TessellaProofs/Core/Transformations` | A finite partition of one cell lifts to a whole-space tiling when translated cells cover the space with pairwise-disjoint interiors. |
| `latticeParallelogram_translates_tile_plane` | `TessellaProofs/Core/Transformations` | For any non-degenerate real plane lattice basis, translates of its closed fundamental parallelogram cover the plane and have pairwise-disjoint interiors. |
| `latticeParallelogram_partition_lifts` | `TessellaProofs/Core/Transformations` | Specializes the finite-cell lifting theorem to the parallelogram generated by any non-degenerate real plane lattice basis. |
| `tiles_plane_of_checks` | `TessellaProofs/Periodic/Cover` | From a finite-cell cover certificate, nearby-pair separation certificate and support-strip bounds, proves the periodic half-plane regions cover the plane and have pairwise-disjoint interiors. |
| `polygons_tile_plane_of_checks`, `tileRegion_eq_convexHull`, `fan_triangle_of_edges` | `TessellaProofs/Periodic/Cover` | The generic fan sign-change argument proves every checked convex counterclockwise polygon's half-plane region equals the convex hull of its vertex list, then transfers whole-plane coverage and disjointness to those polygons. |
| `truncatedTrihexagonalRealBasis_nondegenerate`, `truncatedTrihexagonal_latticeCell_tiles_plane` | `TessellaProofs/Periodic/TilingsGeometry` | Embeds the exact `4.6.12` lattice basis into the real plane, proves it non-degenerate, and applies the fundamental-parallelogram theorem. |
| `truncatedTrihexagonal_tiles_plane`, `truncatedTrihexagonal_polygons_tile_plane`, `truncatedTrihexagonalRealTiles_eq_convexHull` | `TessellaProofs/Periodic/TilingsGeometry` | The six exact `4.6.12` tiles, represented as convex hulls of their vertices, and all lattice translates cover the plane with pairwise-disjoint interiors. The named exact model is covered, not its runtime Float implementation. |
| `<spec>_cell_cover_check`, `<spec>_window_separated_check`, `<spec>_strip_bounded_check`, `<spec>_convex_ccw_check` | `TessellaExact/PeriodicCertificates` | Kernel-checked certificates for the ten other fixed models, including regular `4.8.8`. |
| `<spec>_tiles_plane`, `<spec>_tileRegion_eq_convexHull`, `<spec>_polygons_tile_plane` | `TessellaProofs/Periodic/TilingsGeometry` | Whole-plane coverage, pairwise-disjoint interiors, and convex-hull equivalence for each of those ten exact models on its original lattice basis. |
| `isometry_tile_regular` | `TessellaProofs/Core/Transformations` | Isometries preserve the embedded regular tile's edge lengths and interior dot products. |
| `affineMap_injective`, `affineMap_signed_area` | `TessellaProofs/Core/Transformations` | A nonzero determinant makes the affine map injective, and the determinant scales oriented double area. |
| `triangleMap_vertices`, `triangleMap_injective` | `TessellaProofs/Core/Transformations` | The explicit triangle map sends unit equilateral vertices to the requested base and apex, and is injective for nonzero base and height. |
| `infinite_edge_partners`, `strict_turns`, `signedArea2_pos`, `cut_bounds` | `TessellaProofs/Periodic/TruncatedSquare` | Parametric cells have reversed edge partners; for the nonzero slider range and positive cell size the cut lies in `(0, a/2)`, giving strict turns and positive signed area. |
| `regular_vertex`, `regular_offset`, `zero_cut_octagon`, `zero_cut_diamond`, `square_vertex` | `TessellaProofs/Periodic/TruncatedSquare` | The regular-cut vertices and offsets match 4.8.8; at zero cut the vertices collapse to the existing square and a point. |
| `tilePolygons_tile_plane`, `tileRegion_eq_convexHull`, `polygons_tile_plane` | `TessellaProofs/Periodic/TruncatedSquareCover` | For every exact-real `0 < c < a/2`, the parameterized vertex polygons cover the plane with pairwise-disjoint interiors; their half-plane representation is proved equal to the same ordered vertex lists. |
| `rendererCell_eq`, `rendererCell_proper_cut` | `TessellaProofs/Periodic/TruncatedSquare` | The exact-real cell constructor is the renderer's `cutSquareCell`, with the same size, cut and ordered vertices; its cut stays proper through slider endpoint `s = 1`. |
| `squarePolygons_tile_plane`, `slider_zero_squarePolygons_tile_plane`, `slider_tilePolygons_tile_plane`, `closed_slider_tilePolygons_tile_plane` | `TessellaProofs/Periodic/TruncatedSquareCover` | Coverage and pairwise-disjoint interiors throughout `[0, 1]`: the closed-slider theorem selects one square per cell at `s = 0` and the octagon and diamond per cell at positive slider values. |
| `ammannTile_unit_edges_and_pos_area` | `TessellaProofs/AmmannBeenker/Zeta8` | Every Ammann–Beenker dual tile over `ℤ[ζ₈]` has four unit-length edges and strictly positive signed area. |
| `native_renders_generated_tiles` | `TessellaProofs/Runtime/AmmannBeenker` | A successful native export renders tiles from the guarded generator, each with exact unit edges and positive signed area before Float conversion. |
| `accepted_iff_mem_interior`, `acceptedTieBreak_stable` | `TessellaProofs/AmmannBeenker/Geometry`, `TessellaProofs/AmmannBeenker/Tie` | For nonsingular points, acceptance is membership in the projected open cube; for any finite set the tie-break agrees with a sufficiently small fixed-direction push. |
| `accepted_base_candidates_bounds`, `accepted_base_has_indices`, `slider_margins_nonsingular` | `TessellaProofs/AmmannBeenker/Window` | Every accepted base is in the searched coordinate ranges and, inside the query box, has corresponding loop indices; slider shifts have no window-boundary ties. |
| `accepted_base_real_viewport` | `TessellaProofs/AmmannBeenker/Geometry` | An accepted base within two unit edges of the viewport lies inside the ideal real-arithmetic padded query, not necessarily the Float-computed query. |
| `mem_generateBox_iff`, `native_renders_accepted_faces` | `TessellaProofs/AmmannBeenker/Window`, `TessellaProofs/Runtime/AmmannBeenkerWindow` | Successful generation emits exactly the accepted faces in the integer query box, and a successful native export renders those tiles. |
| `faceAccepted_iff_complementary_coordinates` | `TessellaProofs/AmmannBeenker/FaceDomain` | At a nonsingular shift, the four-corner acceptance test is equivalent to membership in the open parallelogram of the complementary hidden generators. |
| `accepted_faces_interior_unique_all`, `generated_faces_interior_unique` | `TessellaProofs/AmmannBeenker/Disjoint` | For every exact shift, accepted faces (and generated tiles) sharing a point in their open page parallelograms are identical, including singular tie-break cases. |
| `accepted_faces_cover_plane_nonsingular`, `accepted_faces_cover_plane` | `TessellaProofs/AmmannBeenker/Cover` | Closed accepted page faces cover the plane, first for nonsingular multigrids and then for every exact shift. |
| `accepted_faces_polygons_tile_plane`, `generated_polygons_interiors_disjoint` | `TessellaProofs/AmmannBeenker/Polygon` | Convex hulls of accepted exact renderer vertices cover the plane with pairwise-disjoint interiors; generated polygons inherit interior disjointness. |
| `native_renders_generated_tiles` | `TessellaProofs/Runtime/AmmannBeenkerWindow` | A successful cut-and-project export renders exactly the generated tiles, with unit edges and positive signed area before Float conversion. |
| `deflation_toComplex`, `outline_edge_normSq` | `TessellaProofs/Penrose/P1` | Exact P1 deflation maps to `φ⁻²`; every edge in an exact renderer outline has the common squared length. |
| `levelScales_safe_through_depth`, `substitution_path_int64`, `substitution_path_vertices_int64`, `generate_int64_safe`, `p1_export_int64_safe` | `TessellaProofs/Runtime/P1Bounds`, `TessellaProofs/Runtime/P1Provenance`, `TessellaProofs/Runtime/P1` | Through depth 24, returned exact P1 centers and outline vertices fit signed 64 bits, including those rendered by successful native exports. The arbitrary-precision intermediate computations are not covered. |
| `safePoint_int64`, `safePoint_bucket_int64`, `render_points_safe`, `p1_export_renders_exact_outlines` | `TessellaProofs/Runtime/P1Bounds`, `TessellaProofs/Runtime/P1` | Checked coordinates and bucket inputs fit signed 64 bits; successful exports check all rendered vertices and render exact outlines with the proved edge lengths. |
| `star_edges_normSq` | `TessellaProofs/Penrose/P1` | Every tip-to-notch and notch-to-tip edge of the exact `ℤ[ζ₁₀]` P1 star has the same nonzero squared edge length in `ℂ`. |

## Module guide

The substitution, wheel, pairing, boundary and P1 modules below live in
`TessellaProofs/Penrose/`.

### Substitution core

- `Plane.lean`: points, `lerp`, signed area, squared distance.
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

- `Wheel.lean`: exact trigonometric P2 and P3 wheels; nondegenerate for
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
- `P3WheelEdges.lean`: the P3 edge grammar and edge-compatibility induction
  hold at every finite depth. The unique same-kind seam-partner theorem applies
  inside the stated closed inner disk; this is not a whole-wheel pairing claim.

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
  3×3 patch. `TessellaProofs/Periodic/Q3Real.lean` proves the coordinate map preserves
  arithmetic and is injective into `ℝ`.
- `TessellaExact/Zeta10.lean`: normal-form elements of `ℤ[ζ₁₀]` as four `Int`
  coefficients with executable arithmetic.
- `TessellaExact/AmmannBeenker.lean` defines exact `ℤ[ζ₈]` tile data.
  `TessellaNative/AmmannBeenker.lean` owns Float multigrid selection and
  viewport generation. `TessellaProofs/Runtime/AmmannBeenker.lean` connects
  those exact tiles and their individual geometry to the native export.
- `TessellaExact/AmmannBeenkerWindow.lean` implements the exact cut-and-project
  window and integer-box enumeration. `TessellaNative/AmmannBeenkerWindow.lean`
  owns the Float viewport query and runtime wrapper. In
  `TessellaProofs/AmmannBeenker/`, `Window.lean`, `Tie.lean`, `Geometry.lean`,
  `Disjoint.lean`, `Potential.lean`, `Cover.lean` and `Polygon.lean`, with
  `TessellaProofs/Runtime/AmmannBeenkerWindow.lean`, prove the window,
  finite tie-break, exact plane tiling, integer-box enumeration and native-render
  results listed above; they do not prove Float viewport completeness or Float
  output accuracy.
- `TessellaExact/P1Generator.lean` implements exact P1 substitutions, exact
  center/rotation deduplication and exact-arithmetic candidate tests.
  `TessellaNative/P1Generator.lean` owns Float viewport pruning, rendering and
  explicit resource checks.
- `TessellaProofs/Penrose/Zeta10.lean`: its `CommRing` structure, a ring homomorphism
  into `ℂ`, and `toComplexHom_injective`.
- `TessellaProofs/Penrose/P2.lean`, `TessellaProofs/Penrose/P2Bridge.lean`: the P2 model over `ℂ` (wheel
  rotations are powers of `ζ₁₀`) and its agreement with the real-coordinate
  model above.
- `TessellaExact/P2.lean`: the exact P2 generator. `TessellaNative/P2.lean`
  owns Float-box pruning and host output conversion. The merge uses
  an array of buckets indexed by a seam hash that is the same for either direction
  of a seam; `mergeHalves_fast_eq_spec` proves it
  returns exactly what the direct scan returns, and the scan remains as the
  specification. Rotation is exact: `Zeta10.rotate k` multiplies by `ζ₁₀ ^ k`,
  `generateHalvesRotated_eq_map` shows a rotated wheel generates the rotated
  halves of the unrotated one (subdivision commutes with rotation), and
  `mergeHalves_rotate` shows seam pairing commutes with it, so
  `mergeHalves_generateHalvesRotated` gives the rotated tiles of the unrotated
  patch. The pairing theorem above is about the unrotated unpruned generator;
  these lemmas carry it to every rotation.
- `TessellaProofs/Penrose/ExactP2.lean`: the correspondence and pairing theorems above.
- `TessellaProofs/Runtime/P2Bounds.lean`: coefficient and intermediate bounds for the
  recursive rotated generator, including after Float-box pruning.
- `TessellaProofs/Runtime/P2.lean`: correspondence between the native P2 loop and
  the recursive generator, including the half-count limit's early exit.

## Layout and build

| Directory | Contents |
| --- | --- |
| `TessellaProofs` | Mathlib proofs in `Core`, `Periodic`, `Penrose`, `AmmannBeenker`, `E8` and `Runtime` (native correspondence and bounds). |
| `TessellaExact` | Executable exact models; imports nothing from Mathlib. |
| `TessellaNative` | `@[export]` C entry points over the exact generators; see [`../native`](../native). |
| `TessellaBench` | `bench_native`, a compiled benchmark and checksum tool. |

From this directory:

```sh
sh get-mathlib-cache.sh   # download prebuilt Mathlib; re-run after adding a Mathlib import
lake build                # all proof libraries
lake build TessellaExact  # only the Mathlib-free library
bash check-headline-axioms.sh
```

To reproduce the periodic symmetry witnesses, run from this directory:

```sh
nice -n 10 lake env lean --run GeneratePeriodicSymmetry.lean
nice -n 10 lake build TessellaExact.PeriodicSymmetryCertificates
```

The generator proposes explicit witnesses and rejects invalid certificates,
incomplete vertex orbits, or failed affine composition relations modulo the
lattice. The generated theorem bodies independently check
those witnesses in Lean's kernel; execution of the generator is not trusted.

## Lean in the browser

`TessellaNative` exports the exact generators as C entry points, and
[`../native`](../native) holds the bridge and runtime shims. `npm run build:wasm`
compiles Lean's runtime, the generated C and the bridge to
`generated/lean-native/tessella-core.wasm` (gitignored). Vite emits a hashed
browser asset; the Cloudflare Worker imports the generated Wasm directly.
The host-specific loaders configure `client/src/lib/native/lean-native.ts`, and
`nativeGeneratorBackend` exposes it to the app. The
browser registry, Worker and inspection tools use this core directly. There is
no TypeScript tile-generator fallback: module-load errors and resource refusals
are surfaced to the host.

The P2 entry point generates the exact wheel at radius 1, rotates it exactly by a
whole number of 36° steps (the app only needs 0 or 1), and prunes against the
host-aligned box in that unit space; only host scale enters when exact coordinates
are converted to floats. Records are `[kind, vertexCount, x0, y0, ...]`, with kind
`0` for a kite and `1` for a dart (3.4.6.4: `0` hexagon, `1` square, `2` triangle).

The geometry suites test native output for coverage and edge matching in
bounded samples, prototile shape invariants, distant coordinates, P2/P3
viewport continuity, explicit refusal behavior and steady-state Wasm memory.
They do not compare against the removed TypeScript generators.

### Experimental WGSL generation

`npm run build:wgsl` runs a Lean executable that emits
the specialized hexagonal shader and general periodic shaders from the exact
specifications and shared generator transforms. It emits lattice metadata for
host-side window selection. The continuously variable truncated-square cell
is shared with the CPU generator, with a separate asset for its zero-cut case.
The WebGPU renderer uses these shaders by default for all eleven periodic
tilings, including fills and owned grid edges, with automatic Wasm fallback.
The generated WGSL and metadata are required for Vite builds and are bundled
into hashed JavaScript chunks.
Use `?periodicWgsl=0` to disable the direct path.

Lean proves correspondence for idealized quadratic expressions and proves
that the specialized hexagonal intermediates fit `i32` when each relative
lattice index is within ±1,000,000. It also checks edge ownership for the eleven
fixed specifications. These results do not verify the WGSL printer,
GPU compiler or driver, or floating-point rounding. Run
`npm run test:periodic-wgsl` to compile the emitted functions with headless
WebGPU and check sample vertices; this is not a rendering-parity test.
`npm run test:periodic-wgsl-parity` compares WebGPU pixels against the
Wasm-packed renderer and checks default selection and fallback behavior.

### Measurements

`node scripts/bench-generators.mjs [--iterations N]` compares matched requests
from the same Lean source compiled natively and to WebAssembly. Build the
benchmark executable with `lake build bench_native` and the Wasm module with
`npm run build:wasm` first. The script reports P2 subdivision/merge/float-export
phases from native Lean and compares those totals and tile counts with Wasm;
the Wasm timings include copying flat records out of linear memory and counting
their tile/half records. It also compares rhombitrihexagonal output through
periodic generator ID 9. Results depend on the machine and are written under
ignored `tmp/bench-results`; no TypeScript baseline is retained.

### What the profile found

A CPU profile of the first WebAssembly build (`npm run build:wasm -- --profile`
keeps function names) showed 30% of the time in `Float.ofScientific` and big-number
helpers, and 43% in the allocator, not in the generators. Two causes, both from
32-bit WebAssembly, where Lean's small numbers stop at 2³¹:

- `Float.ofNat` and `Float.ofInt` compare their input with the literal 2⁵³, a heap
  big number on 32-bit, created and freed on every call.
- A Float literal such as `3.0` is built with `Float.ofScientific`. Lean lifts it
  into a once-computed constant only where a function is compiled on its own;
  where `Q3.toFloat` is inlined into the output loop it was rebuilt for every
  vertex.

`TessellaNative/FloatOf.lean` converts through `Int64` and `UInt64` instead, and
the hot loops write `floatOfNat 3` for `3.0`. Output is bit-identical (the smoke
test compares checksums) and 3.4.6.4 got about four times faster in WebAssembly.

### Memory

Lean 4.36's generated stdlib leaked one object per `Float.ofNat` and
`Float.ofInt` call on 32-bit targets: a literal above 2³¹ is a heap object there
and was never released. WebAssembly is 32-bit, so memory grew by several
megabytes per call. Lean 4.37 releases it. `npm run native:leaks` builds the same
runtime configuration as a 32-bit native program and runs it under Valgrind,
failing if retained heap grows between 1 and 5 calls. Deep high-precision paths
are checked separately by the WebAssembly memory-flatness tests.
