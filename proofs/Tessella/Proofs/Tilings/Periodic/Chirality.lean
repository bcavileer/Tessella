module

public import Tessella.Proofs.Tilings.Periodic.Symmetry
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Complex.Isometry
import Mathlib.Tactic.IntervalCases

/-!
# Geometric chirality of the snub hexagonal model
-/

public section

namespace Tessella.Exact

open PeriodicSpec

@[expose] def snubHexagonalReflection (k : Fin 6) : LinearMotion 3 :=
  let p := snubHexagonalSpec.cellTiles[0]!.vertices[k.val]!
  reflectionMotion p.x p.y

theorem snubHexagonal_reflection_numerator_ne (k : Fin 6) (i j : Int) :
    (snubHexagonalReflection k).numerator snubHexagonalSpec.latticeU ≠
      (snubHexagonalSpec.cellOffset i j).scale 2 := by
  have qa {d : Int} (x y : QuadraticInt d) : x + y = QuadraticInt.add x y := rfl
  have qm {d : Int} (x y : QuadraticInt d) : x * y = QuadraticInt.mul x y := rfl
  have qn {d : Int} (x : QuadraticInt d) : -x = QuadraticInt.neg x := rfl
  have pa {d : Int} (x y : PointQ d) : x + y = PointQ.add x y := rfl
  fin_cases k <;> intro h
  all_goals
    have hx := congrArg (fun p : PointQ 3 => p.x.a) h
    have hy := congrArg (fun p : PointQ 3 => p.y.b) h
    norm_num [snubHexagonalReflection, reflectionMotion, LinearMotion.numerator,
      snubHexagonalSpec, cellOffset, PointQ.scale, PointQ.add,
      q3, p3, qa, qm, qn, pa, QuadraticInt.add, QuadraticInt.mul, QuadraticInt.scale,
      QuadraticInt.neg] at hx hy
    omega

noncomputable def snubHexagonalCenter (t : Fin 9) : ℂ :=
  match t.val with
  | 0 => 0
  | 1 => ⟨2, 2 * Real.sqrt 3 / 3⟩
  | 2 => ⟨3, Real.sqrt 3 / 3⟩
  | 3 => ⟨2, 4 * Real.sqrt 3 / 3⟩
  | 4 => ⟨1, 5 * Real.sqrt 3 / 3⟩
  | 5 => ⟨0, 4 * Real.sqrt 3 / 3⟩
  | 6 => ⟨2, -2 * Real.sqrt 3 / 3⟩
  | 7 => ⟨3, -Real.sqrt 3 / 3⟩
  | _ => ⟨4, 2 * Real.sqrt 3 / 3⟩

noncomputable def snubHexagonalRadius (t : Fin 9) : ℝ :=
  if t.val = 0 then 2 else Real.sqrt (4 / 3)

theorem snubHexagonal_circumradius_sq (t : Fin 9) :
    snubHexagonalRadius t ^ 2 = if t.val = 0 then 4 else 4 / 3 := by
  unfold snubHexagonalRadius
  split_ifs
  · norm_num
  · exact Real.sq_sqrt (by norm_num)

theorem snubHexagonal_vertex_normSq (t : Fin 9) (k : Nat)
    (hk : k < snubHexagonalSpec.cellTiles[t.val]!.vertices.size) :
    Complex.normSq (PointQ.toComplex 1 snubHexagonalSpec.cellTiles[t.val]!.vertices[k]! -
      snubHexagonalCenter t) = if t.val = 0 then 4 else 4 / 3 := by
  have hs : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases t
  all_goals
    norm_num [snubHexagonalSpec] at hk
    interval_cases k
    all_goals
      norm_num [snubHexagonalSpec, q3, p3, snubHexagonalCenter, PointQ.toComplex,
        QuadraticInt.toReal, Complex.normSq_apply]
  all_goals nlinarith [hs]

private theorem circleHull_extremePoints (vertices : Set ℂ) (center : ℂ) (radius : ℝ)
    (h : vertices ⊆ Metric.sphere center radius) :
    (convexHull ℝ vertices).extremePoints ℝ = vertices := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  intro p hp
  have hh : convexHull ℝ vertices ⊆ Metric.closedBall center radius :=
    convexHull_min (h.trans Metric.sphere_subset_closedBall) (convex_closedBall center radius)
  exact inter_extremePoints_subset_extremePoints_of_subset hh
    ⟨subset_convexHull ℝ vertices hp,
      StrictConvexSpace.sphere_subset_extremePoints_closedBall center radius (h hp)⟩

theorem snubHexagonal_vertices_on_sphere
    (index : (Int × Int) × Fin snubHexagonalSpec.cellTiles.size) :
    snubHexagonalSpec.periodicVertexSet index ⊆ Metric.sphere
      (snubHexagonalCenter index.2 + PointQ.toComplex 1
        (snubHexagonalSpec.cellOffset index.1.1 index.1.2))
      (snubHexagonalRadius index.2) := by
  rintro z ⟨k, hk, rfl⟩
  have hn := snubHexagonal_vertex_normSq index.2 k hk
  have hr := snubHexagonal_circumradius_sq index.2
  have hr₀ : 0 ≤ snubHexagonalRadius index.2 := by
    unfold snubHexagonalRadius
    split_ifs <;> positivity
  rw [Metric.mem_sphere, dist_eq_norm, PointQ.toComplex_add]
  have hsub (a b c : ℂ) : (a + b) - (c + b) = a - c := by abel
  rw [hsub]
  rw [Complex.normSq_eq_norm_sq] at hn
  nlinarith [norm_nonneg (PointQ.toComplex 1
    snubHexagonalSpec.cellTiles[index.2.val]!.vertices[k]! - snubHexagonalCenter index.2)]

theorem snubHexagonal_polygon_extremePoints
    (index : (Int × Int) × Fin snubHexagonalSpec.cellTiles.size) :
    (snubHexagonalSpec.periodicPolygon index).extremePoints ℝ =
      snubHexagonalSpec.periodicVertexSet index :=
  circleHull_extremePoints _ _ _ (snubHexagonal_vertices_on_sphere index)

private theorem affineImage_extremePoints (h : ℂ ≃ᵃⁱ[ℝ] ℂ) (s : Set ℂ) :
    h '' s.extremePoints ℝ = (h '' s).extremePoints ℝ := by
  have hsegment (a b : ℂ) :
      h '' openSegment ℝ a b = openSegment ℝ (h a) (h b) :=
    image_openSegment ℝ h.toAffineEquiv.toAffineMap a b
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Set.mem_image_of_mem h hx.1, ?_⟩
    rintro a ⟨a₀, ha, rfl⟩ b ⟨b₀, hb, rfl⟩ hsegment'
    rw [← hsegment] at hsegment'
    obtain ⟨x₀, hx₀, heq⟩ := hsegment'
    have heq' := h.injective heq
    subst x₀
    exact congrArg h (hx.2 ha hb hx₀)
  · intro hz
    obtain ⟨x, hx, rfl⟩ := hz.1
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro a ha b hb hx₀
    have hsegment' : h x ∈ openSegment ℝ (h a) (h b) := by
      rw [← hsegment]
      exact Set.mem_image_of_mem h hx₀
    exact h.injective (hz.2 (Set.mem_image_of_mem h ha) (Set.mem_image_of_mem h hb) hsegment')

private theorem symmetry_vertex_image (h : ℂ ≃ᵃⁱ[ℝ] ℂ)
    (e : ((Int × Int) × Fin snubHexagonalSpec.cellTiles.size) ≃
      ((Int × Int) × Fin snubHexagonalSpec.cellTiles.size))
    (he : ∀ index, h '' snubHexagonalSpec.periodicPolygon index =
      snubHexagonalSpec.periodicPolygon (e index)) (index) :
    h '' snubHexagonalSpec.periodicVertexSet index =
      snubHexagonalSpec.periodicVertexSet (e index) := by
  rw [← snubHexagonal_polygon_extremePoints, affineImage_extremePoints, he,
    snubHexagonal_polygon_extremePoints]

private theorem hexagon_vertex_mem (i j : Int) (k : Fin 6) :
    PointQ.toComplex 1 (snubHexagonalSpec.cellTiles[0]!.vertices[k.val]! +
      snubHexagonalSpec.cellOffset i j) ∈
        snubHexagonalSpec.periodicVertexSet ((i, j), ⟨0, by decide⟩) :=
  ⟨k.val, by simp [snubHexagonalSpec], rfl⟩

private theorem hexagon_opposite_dist (i j : Int) :
    dist
      (PointQ.toComplex 1 (snubHexagonalSpec.cellTiles[0]!.vertices[0]! +
        snubHexagonalSpec.cellOffset i j))
      (PointQ.toComplex 1 (snubHexagonalSpec.cellTiles[0]!.vertices[3]! +
        snubHexagonalSpec.cellOffset i j)) = 4 := by
  rw [PointQ.toComplex_add, PointQ.toComplex_add, dist_add_right]
  norm_num [snubHexagonalSpec, q3, p3, PointQ.toComplex, QuadraticInt.toReal,
    dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
  convert Real.sqrt_sq (show 0 ≤ (4 : ℝ) by norm_num) using 1
  norm_num

theorem snubHexagonal_symmetry_preserves_hexagons (h : ℂ ≃ᵃⁱ[ℝ] ℂ)
    (e : ((Int × Int) × Fin snubHexagonalSpec.cellTiles.size) ≃
      ((Int × Int) × Fin snubHexagonalSpec.cellTiles.size))
    (he : ∀ index, h '' snubHexagonalSpec.periodicPolygon index =
      snubHexagonalSpec.periodicPolygon (e index)) (i j : Int) :
    (e ((i, j), ⟨0, by decide⟩)).2.val = 0 := by
  let index := e ((i, j), ⟨0, by decide⟩)
  have hv := symmetry_vertex_image h e he ((i, j), ⟨0, by decide⟩)
  have hp := Set.mem_image_of_mem h (hexagon_vertex_mem i j ⟨0, by decide⟩)
  have hq := Set.mem_image_of_mem h (hexagon_vertex_mem i j ⟨3, by decide⟩)
  rw [hv] at hp hq
  have hp' := snubHexagonal_vertices_on_sphere index hp
  have hq' := snubHexagonal_vertices_on_sphere index hq
  rw [Metric.mem_sphere] at hp' hq'
  have hd := dist_triangle
    (h (PointQ.toComplex 1 (snubHexagonalSpec.cellTiles[0]!.vertices[0]! +
      snubHexagonalSpec.cellOffset i j)))
    (snubHexagonalCenter index.2 + PointQ.toComplex 1
      (snubHexagonalSpec.cellOffset index.1.1 index.1.2))
    (h (PointQ.toComplex 1 (snubHexagonalSpec.cellTiles[0]!.vertices[3]! +
      snubHexagonalSpec.cellOffset i j)))
  rw [h.isometry.dist_eq, hexagon_opposite_dist, hp', dist_comm, hq'] at hd
  by_contra hn
  have hr : snubHexagonalRadius index.2 = Real.sqrt (4 / 3) := by
    simp [snubHexagonalRadius, index, hn]
  rw [hr] at hd
  have hs : (Real.sqrt (4 / 3 : ℝ)) ^ 2 = 4 / 3 :=
    Real.sq_sqrt (by norm_num)
  nlinarith

private theorem hexagon_center_unique (i j : Int) (z : ℂ)
    (hz : ∀ p ∈ snubHexagonalSpec.periodicVertexSet ((i, j), ⟨0, by decide⟩),
      dist p z = 2) :
    z = PointQ.toComplex 1 (snubHexagonalSpec.cellOffset i j) := by
  have hp := hz _ (hexagon_vertex_mem i j ⟨0, by decide⟩)
  have hq := hz _ (hexagon_vertex_mem i j ⟨3, by decide⟩)
  rw [dist_eq_norm] at hp hq
  have hp₂ := congrArg (fun r : ℝ => r ^ 2) hp
  have hq₂ := congrArg (fun r : ℝ => r ^ 2) hq
  rw [← Complex.normSq_eq_norm_sq, PointQ.toComplex_add] at hp₂ hq₂
  let offset := PointQ.toComplex 1 (snubHexagonalSpec.cellOffset i j)
  change Complex.normSq (PointQ.toComplex 1 snubHexagonalSpec.cellTiles[0]!.vertices[0]! +
    offset - z) = 2 ^ 2 at hp₂
  change Complex.normSq (PointQ.toComplex 1 snubHexagonalSpec.cellTiles[0]!.vertices[3]! +
    offset - z) = 2 ^ 2 at hq₂
  norm_num [snubHexagonalSpec, q3, p3, PointQ.toComplex, QuadraticInt.toReal,
    Complex.normSq_apply] at hp₂ hq₂
  have hn : Complex.normSq (z - offset) = 0 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hn)

theorem snubHexagonal_symmetry_hexagon_center (h : ℂ ≃ᵃⁱ[ℝ] ℂ)
    (e : ((Int × Int) × Fin snubHexagonalSpec.cellTiles.size) ≃
      ((Int × Int) × Fin snubHexagonalSpec.cellTiles.size))
    (he : ∀ index, h '' snubHexagonalSpec.periodicPolygon index =
      snubHexagonalSpec.periodicPolygon (e index)) (i j : Int) :
    h (PointQ.toComplex 1 (snubHexagonalSpec.cellOffset i j)) =
      PointQ.toComplex 1 (snubHexagonalSpec.cellOffset
        (e ((i, j), ⟨0, by decide⟩)).1.1 (e ((i, j), ⟨0, by decide⟩)).1.2) := by
  let index := e ((i, j), ⟨0, by decide⟩)
  have ht : index.2 = ⟨0, by decide⟩ :=
    Fin.ext (snubHexagonal_symmetry_preserves_hexagons h e he i j)
  apply hexagon_center_unique
  intro p hp
  have hp' : p ∈ snubHexagonalSpec.periodicVertexSet index := by
    change p ∈ snubHexagonalSpec.periodicVertexSet (index.1, ⟨0, by decide⟩) at hp
    rw [← ht] at hp
    exact hp
  rw [← symmetry_vertex_image h e he] at hp'
  obtain ⟨q, hq, rfl⟩ := hp'
  rw [h.isometry.dist_eq]
  have hq' := snubHexagonal_vertices_on_sphere ((i, j), ⟨0, by decide⟩) hq
  simpa [Metric.mem_sphere, snubHexagonalCenter, snubHexagonalRadius, dist_eq_norm] using hq'

theorem snubHexagonal_symmetry_linear_lattice (h : ℂ ≃ᵃⁱ[ℝ] ℂ)
    (e : ((Int × Int) × Fin snubHexagonalSpec.cellTiles.size) ≃
      ((Int × Int) × Fin snubHexagonalSpec.cellTiles.size))
    (he : ∀ index, h '' snubHexagonalSpec.periodicPolygon index =
      snubHexagonalSpec.periodicPolygon (e index)) :
    ∃ i j : Int, h.linearIsometryEquiv (PointQ.toComplex 1 snubHexagonalSpec.latticeU) =
      PointQ.toComplex 1 (snubHexagonalSpec.cellOffset i j) := by
  have hu := snubHexagonal_symmetry_hexagon_center h e he 1 0
  have hz := snubHexagonal_symmetry_hexagon_center h e he 0 0
  simp only [cellOffset_toComplex, Int.cast_one, Int.cast_zero, one_smul,
    zero_smul, add_zero] at hu hz
  have hl := h.map_vsub (PointQ.toComplex 1 snubHexagonalSpec.latticeU) (0 : ℂ)
  change h.linearIsometryEquiv (PointQ.toComplex 1 snubHexagonalSpec.latticeU - 0) =
    h (PointQ.toComplex 1 snubHexagonalSpec.latticeU) - h 0 at hl
  rw [sub_zero, hu, hz] at hl
  refine ⟨(e ((1, 0), ⟨0, by decide⟩)).1.1 - (e ((0, 0), ⟨0, by decide⟩)).1.1,
    (e ((1, 0), ⟨0, by decide⟩)).1.2 - (e ((0, 0), ⟨0, by decide⟩)).1.2, ?_⟩
  rw [hl, cellOffset_toComplex]
  simp only [Int.cast_sub, sub_smul]
  abel

private theorem reflection_point_toComplex {d : Int} (hd : 0 ≤ d) (p q : PointQ d) :
    PointQ.toComplex 1 ((reflectionMotion p.x p.y).numerator q) =
      PointQ.toComplex 1 p * star (PointQ.toComplex 1 q) := by
  have hn (x : QuadraticInt d) : (-x).toReal = -x.toReal := by
    change (QuadraticInt.neg x).toReal = _
    exact QuadraticInt.toReal_neg x
  rw [← LinearMotion.linearNumerator_toComplex _ hd]
  apply Complex.ext <;>
    simp [LinearMotion.linearNumerator, reflectionMotion, PointQ.toComplex, hn, add_comm]

private theorem pointToComplex_injective_three :
    Function.Injective (PointQ.toComplex 1 : PointQ 3 → ℂ) := by
  intro p q h
  cases p with
  | mk px py =>
    cases q with
    | mk qx qy =>
      have hx : px.toReal = qx.toReal := by
        simpa [PointQ.toComplex] using congrArg Complex.re h
      have hy : py.toReal = qy.toReal := by
        simpa [PointQ.toComplex] using congrArg Complex.im h
      rw [QuadraticInt.toReal_injective_three hx, QuadraticInt.toReal_injective_three hy]

private theorem symmetry_hexagon_linear_vertex (h : ℂ ≃ᵃⁱ[ℝ] ℂ)
    (e : ((Int × Int) × Fin snubHexagonalSpec.cellTiles.size) ≃
      ((Int × Int) × Fin snubHexagonalSpec.cellTiles.size))
    (he : ∀ index, h '' snubHexagonalSpec.periodicPolygon index =
      snubHexagonalSpec.periodicPolygon (e index)) :
    ∃ k : Fin 6, h.linearIsometryEquiv 2 =
      PointQ.toComplex 1 snubHexagonalSpec.cellTiles[0]!.vertices[k.val]! := by
  let index := e ((0, 0), ⟨0, by decide⟩)
  have ht : index.2 = ⟨0, by decide⟩ :=
    Fin.ext (snubHexagonal_symmetry_preserves_hexagons h e he 0 0)
  have hp := Set.mem_image_of_mem h (hexagon_vertex_mem 0 0 ⟨0, by decide⟩)
  rw [symmetry_vertex_image h e he] at hp
  have hbase : PointQ.toComplex 1 snubHexagonalSpec.cellTiles[0]!.vertices[0]! = 2 := by
    norm_num [snubHexagonalSpec, q3, p3, PointQ.toComplex, QuadraticInt.toReal]
    apply Complex.ext <;> norm_num
  have hp' : h 2 ∈ snubHexagonalSpec.periodicVertexSet index := by
    simpa only [PointQ.toComplex_add, cellOffset_toComplex, Int.cast_zero, zero_smul,
      zero_add, add_zero, hbase] using hp
  obtain ⟨k, hk, hp'⟩ := hp'
  change k < snubHexagonalSpec.cellTiles[index.2.val]!.vertices.size at hk
  change h 2 = PointQ.toComplex 1 (snubHexagonalSpec.cellTiles[index.2.val]!.vertices[k]! +
    snubHexagonalSpec.cellOffset index.1.1 index.1.2) at hp'
  rw [ht] at hk hp'
  norm_num [snubHexagonalSpec] at hk
  refine ⟨⟨k, hk⟩, ?_⟩
  have hz := snubHexagonal_symmetry_hexagon_center h e he 0 0
  simp only [cellOffset_toComplex, Int.cast_zero, zero_smul, zero_add] at hz
  have hl := h.map_vsub (2 : ℂ) 0
  change h.linearIsometryEquiv (2 - 0) = h 2 - h 0 at hl
  rw [sub_zero, hp', PointQ.toComplex_add] at hl
  have hz' : h 0 = PointQ.toComplex 1 (snubHexagonalSpec.cellOffset index.1.1 index.1.2) := by
    simpa only [cellOffset_toComplex] using hz
  rw [hz', add_sub_cancel_right] at hl
  exact hl

/-- Every geometric symmetry of the infinite snub-hexagonal polygon family
has an orientation-preserving linear part. -/
theorem snubHexagonal_symmetry_linear_rotation (h : ℂ ≃ᵃⁱ[ℝ] ℂ)
    (hh : snubHexagonalSpec.IsTilingSymmetry h) :
    ∃ a : Circle, h.linearIsometryEquiv = rotation a := by
  obtain ⟨e, he⟩ := hh
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex h.linearIsometryEquiv
  · exact ⟨a, ha⟩
  · obtain ⟨k, hk⟩ := symmetry_hexagon_linear_vertex h e he
    obtain ⟨i, j, hl⟩ := snubHexagonal_symmetry_linear_lattice h e he
    have hc (z : ℂ) : h.linearIsometryEquiv z = (a : ℂ) * star z := by
      rw [ha]
      rfl
    have hk' : (a : ℂ) * 2 =
        PointQ.toComplex 1 snubHexagonalSpec.cellTiles[0]!.vertices[k.val]! := by
      simpa [hc] using hk
    have hnum : PointQ.toComplex 1
        ((snubHexagonalReflection k).numerator snubHexagonalSpec.latticeU) =
        PointQ.toComplex 1 ((snubHexagonalSpec.cellOffset i j).scale 2) := by
      rw [snubHexagonalReflection, reflection_point_toComplex (by norm_num)]
      rw [← hk']
      calc
        (a : ℂ) * 2 * star (PointQ.toComplex 1 snubHexagonalSpec.latticeU) =
            2 * h.linearIsometryEquiv (PointQ.toComplex 1 snubHexagonalSpec.latticeU) := by
          rw [hc]
          ring
        _ = 2 * PointQ.toComplex 1 (snubHexagonalSpec.cellOffset i j) := by rw [hl]
        _ = PointQ.toComplex 1 ((snubHexagonalSpec.cellOffset i j).scale 2) := by
          rw [pointToComplex_scale]
          simp [Complex.real_smul]
    exact False.elim (snubHexagonal_reflection_numerator_ne k i j
      (pointToComplex_injective_three hnum))

theorem snubHexagonal_chiral (h : ℂ ≃ᵃⁱ[ℝ] ℂ)
    (hh : snubHexagonalSpec.IsTilingSymmetry h) :
    ¬ ∃ a : Circle, h.linearIsometryEquiv = Complex.conjLIE.trans (rotation a) := by
  obtain ⟨b, hb⟩ := snubHexagonal_symmetry_linear_rotation h hh
  rintro ⟨a, ha⟩
  have heq := hb.symm.trans ha
  have h₁ := congrArg (fun f : ℂ ≃ₗᵢ[ℝ] ℂ => f 1) heq
  have hI := congrArg (fun f : ℂ ≃ₗᵢ[ℝ] ℂ => f Complex.I) heq
  have hba : (b : ℂ) = (a : ℂ) := by simpa using h₁
  have hbad : rotation b Complex.I = rotation b (-Complex.I) := by
    simpa [hba] using hI
  have hbad' := (rotation b).injective hbad
  have him := congrArg Complex.im hbad'
  norm_num at him

end Tessella.Exact
