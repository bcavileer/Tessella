module

public import TessellaProofs.WheelScale

@[expose] public section

namespace TessellaProofs

def PointInWheelDisk (p : Point) (radius : ℝ) : Prop :=
  squaredDistance p wheelOrigin ≤ radius ^ 2

def TriangleInWheelDisk (tri : Triangle) (radius : ℝ) : Prop :=
  PointInWheelDisk tri.a radius ∧ PointInWheelDisk tri.b radius ∧
    PointInWheelDisk tri.c radius

def TriangleHasVertex (tri : Triangle) (p : Point) : Prop :=
  p = tri.a ∨ p = tri.b ∨ p = tri.c

theorem squaredDistance_pos_of_ne {a b : Point} (hab : a ≠ b) :
    0 < squaredDistance a b := by
  have hnonneg : 0 ≤ squaredDistance a b := by simp [squaredDistance]; positivity
  by_contra hn
  have hz : squaredDistance a b = 0 := le_antisymm (le_of_not_gt hn) hnonneg
  simp only [squaredDistance] at hz
  have hx : a.x = b.x := by nlinarith [sq_nonneg (a.x - b.x), sq_nonneg (a.y - b.y)]
  have hy : a.y = b.y := by nlinarith [sq_nonneg (a.x - b.x), sq_nonneg (a.y - b.y)]
  apply hab
  cases a; cases b; simp_all

theorem lerp_in_wheel_disk (a b : Point) (radius t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (ha : PointInWheelDisk a radius) (hb : PointInWheelDisk b radius) :
    PointInWheelDisk (lerp a b t) radius := by
  unfold PointInWheelDisk at *
  rw [squaredDistance_lerp_left]
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 - t by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hb ht₀
  have hn : 0 ≤ squaredDistance a b := by simp [squaredDistance]; positivity
  have hm := mul_nonneg (mul_nonneg ht₀ (show 0 ≤ 1 - t by linarith)) hn
  nlinarith

theorem lerp_strictly_in_wheel_disk (a b : Point) (radius t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (ha : PointInWheelDisk a radius)
    (hb : PointInWheelDisk b radius) (hne : a ≠ b) :
    squaredDistance (lerp a b t) wheelOrigin < radius ^ 2 := by
  unfold PointInWheelDisk at *
  rw [squaredDistance_lerp_left]
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 - t by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hb (le_of_lt ht₀)
  have hm := mul_pos (mul_pos ht₀ (show 0 < 1 - t by linarith))
    (squaredDistance_pos_of_ne hne)
  nlinarith

theorem lerp_wheel_circle_eq_endpoint (a b : Point) (radius t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (ha : PointInWheelDisk a radius)
    (hb : PointInWheelDisk b radius)
    (he : squaredDistance (lerp a b t) wheelOrigin = radius ^ 2) :
    lerp a b t = a ∨ lerp a b t = b := by
  by_cases hab : a = b
  · left
    subst b
    cases a
    simp [lerp]
    constructor <;> ring
  · have hs := lerp_strictly_in_wheel_disk a b radius t ht₀ ht₁ ha hb hab
    linarith

theorem p2_child_in_wheel_disk (tri child : Triangle) (radius t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hd : TriangleInWheelDisk tri radius)
    (hc : child ∈ p2Children tri t) : TriangleInWheelDisk child radius := by
  obtain ⟨ha, hb, hc'⟩ := hd
  have hab := lerp_in_wheel_disk tri.a tri.b radius t ht₀ ht₁ ha hb
  have hbc := lerp_in_wheel_disk tri.b tri.c radius t ht₀ ht₁ hb hc'
  have hca := lerp_in_wheel_disk tri.c tri.a radius t ht₀ ht₁ hc' ha
  cases tri with
  | mk kind a b c =>
    cases kind <;> simp only [p2Children, Bool.true_eq_false, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    all_goals rcases hc with rfl | rfl | rfl <;> simp_all [TriangleInWheelDisk]

theorem p3_child_in_wheel_disk (tri child : Triangle) (radius t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hd : TriangleInWheelDisk tri radius)
    (hc : child ∈ p3Children tri t) : TriangleInWheelDisk child radius := by
  obtain ⟨ha, hb, hc'⟩ := hd
  have hab := lerp_in_wheel_disk tri.a tri.b radius t ht₀ ht₁ ha hb
  have hba := lerp_in_wheel_disk tri.b tri.a radius t ht₀ ht₁ hb ha
  have hbc := lerp_in_wheel_disk tri.b tri.c radius t ht₀ ht₁ hb hc'
  cases tri with
  | mk kind a b c =>
    cases kind <;> simp only [p3Children, Bool.true_eq_false, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    all_goals rcases hc with rfl | rfl | rfl <;> simp_all [TriangleInWheelDisk]

theorem p2_child_circle_vertex_inherited (tri child : Triangle) (radius t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hd : TriangleInWheelDisk tri radius)
    (hc : child ∈ p2Children tri t) (p : Point) (hp : TriangleHasVertex child p)
    (hpbd : squaredDistance p wheelOrigin = radius ^ 2) : TriangleHasVertex tri p := by
  obtain ⟨ha, hb, hc'⟩ := hd
  have hab := lerp_wheel_circle_eq_endpoint tri.a tri.b radius t ht₀ ht₁ ha hb
  have hbc := lerp_wheel_circle_eq_endpoint tri.b tri.c radius t ht₀ ht₁ hb hc'
  have hca := lerp_wheel_circle_eq_endpoint tri.c tri.a radius t ht₀ ht₁ hc' ha
  cases tri with
  | mk kind a b c =>
    cases kind <;> simp only [p2Children, Bool.true_eq_false, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    all_goals rcases hc with rfl | rfl | rfl <;> simp_all [TriangleHasVertex] <;> grind

theorem p3_child_circle_vertex_inherited (tri child : Triangle) (radius t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hd : TriangleInWheelDisk tri radius)
    (hc : child ∈ p3Children tri t) (p : Point) (hp : TriangleHasVertex child p)
    (hpbd : squaredDistance p wheelOrigin = radius ^ 2) : TriangleHasVertex tri p := by
  obtain ⟨ha, hb, hc'⟩ := hd
  have hab := lerp_wheel_circle_eq_endpoint tri.a tri.b radius t ht₀ ht₁ ha hb
  have hba := lerp_wheel_circle_eq_endpoint tri.b tri.a radius t ht₀ ht₁ hb ha
  have hbc := lerp_wheel_circle_eq_endpoint tri.b tri.c radius t ht₀ ht₁ hb hc'
  cases tri with
  | mk kind a b c =>
    cases kind <;> simp only [p3Children, Bool.true_eq_false, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    all_goals rcases hc with rfl | rfl | rfl <;> simp_all [TriangleHasVertex] <;> grind

theorem descendant_circle_vertex_inherited (step : Triangle → List Triangle)
    (root tri : Triangle) (n : ℕ) (radius : ℝ) (hr : TriangleInWheelDisk root radius)
    (hstep : ∀ a b, TriangleInWheelDisk a radius → b ∈ step a → TriangleInWheelDisk b radius)
    (hboundary : ∀ a b, TriangleInWheelDisk a radius → b ∈ step a → ∀ p,
      TriangleHasVertex b p → squaredDistance p wheelOrigin = radius ^ 2 →
        TriangleHasVertex a p)
    (hd : DescendantAt step n root tri) :
    TriangleInWheelDisk tri radius ∧ ∀ p, TriangleHasVertex tri p →
      squaredDistance p wheelOrigin = radius ^ 2 → TriangleHasVertex root p := by
  induction hd with
  | zero => exact ⟨hr, fun _ hp _ => hp⟩
  | next hp hc ih =>
    have ih := ih hr
    refine ⟨hstep _ _ ih.1 hc, ?_⟩
    intro p hp hpbd
    exact ih.2 p (hboundary _ _ ih.1 hc p hp hpbd) hpbd

theorem p2_wheel_seed_in_disk (radius rotation : ℝ) (i : ℕ) (positive : Bool) :
    TriangleInWheelDisk (p2WheelTriangle radius rotation i positive) radius := by
  simp [TriangleInWheelDisk, PointInWheelDisk, p2WheelTriangle,
    wheel_ray_squared_distance_origin, squaredDistance_self, sq_nonneg]

theorem p3_wheel_seed_in_disk (radius rotation : ℝ) (i : ℕ) :
    TriangleInWheelDisk (p3WheelTriangle radius rotation i) radius := by
  unfold p3WheelTriangle
  split <;> simp [TriangleInWheelDisk, PointInWheelDisk, wheel_ray_squared_distance_origin,
    squaredDistance_self, sq_nonneg]

theorem p2_wheel_descendant_circle_vertex_inherited (radius rotation : ℝ)
    (i : ℕ) (positive : Bool) (n : ℕ) (tri : Triangle)
    (hd : DescendantAt (fun x => p2Children x inverseGoldenRatio) n
      (p2WheelTriangle radius rotation i positive) tri) :
    TriangleInWheelDisk tri radius ∧ ∀ p, TriangleHasVertex tri p →
      squaredDistance p wheelOrigin = radius ^ 2 →
        TriangleHasVertex (p2WheelTriangle radius rotation i positive) p := by
  apply descendant_circle_vertex_inherited _ _ _ _ _
    (p2_wheel_seed_in_disk radius rotation i positive) ?_ ?_ hd
  · exact fun a b ha hb => p2_child_in_wheel_disk a b radius inverseGoldenRatio
      (le_of_lt inverse_golden_ratio_range.1) (le_of_lt inverse_golden_ratio_range.2) ha hb
  · exact fun a b ha hb => p2_child_circle_vertex_inherited a b radius inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 ha hb

theorem p3_wheel_descendant_circle_vertex_inherited (radius rotation : ℝ)
    (i : ℕ) (n : ℕ) (tri : Triangle)
    (hd : DescendantAt (fun x => p3Children x inverseGoldenRatio) n
      (p3WheelTriangle radius rotation i) tri) :
    TriangleInWheelDisk tri radius ∧ ∀ p, TriangleHasVertex tri p →
      squaredDistance p wheelOrigin = radius ^ 2 →
        TriangleHasVertex (p3WheelTriangle radius rotation i) p := by
  apply descendant_circle_vertex_inherited _ _ _ _ _
    (p3_wheel_seed_in_disk radius rotation i) ?_ ?_ hd
  · exact fun a b ha hb => p3_child_in_wheel_disk a b radius inverseGoldenRatio
      (le_of_lt inverse_golden_ratio_range.1) (le_of_lt inverse_golden_ratio_range.2) ha hb
  · exact fun a b ha hb => p3_child_circle_vertex_inherited a b radius inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 ha hb

theorem nondegenerate_first_vertices_ne (tri : Triangle) (h : TriangleNondegenerate tri) :
    tri.a ≠ tri.b := by
  intro he
  apply h
  simp only [TriangleNondegenerate, triangleDeterminant] at *
  rw [← he]
  ring

theorem nondegenerate_last_first_vertices_ne (tri : Triangle)
    (h : TriangleNondegenerate tri) : tri.c ≠ tri.a := by
  intro he
  apply h
  simp only [TriangleNondegenerate, triangleDeterminant] at *
  rw [he]
  ring

theorem p2_true_child_b_strictly_in_wheel_disk (tri child : Triangle) (radius t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hd : TriangleInWheelDisk tri radius)
    (hn : TriangleNondegenerate tri) (hc : child ∈ p2Children tri t)
    (ht : child.kind = true) : squaredDistance child.b wheelOrigin < radius ^ 2 := by
  obtain ⟨ha, hb, hc'⟩ := hd
  have hab := lerp_strictly_in_wheel_disk tri.a tri.b radius t ht₀ ht₁ ha hb
    (nondegenerate_first_vertices_ne tri hn)
  have hca := lerp_strictly_in_wheel_disk tri.c tri.a radius t ht₀ ht₁ hc' ha
    (nondegenerate_last_first_vertices_ne tri hn)
  cases tri with
  | mk kind a b c =>
    cases kind <;> simp only [p2Children, Bool.true_eq_false, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    all_goals rcases hc with rfl | rfl | rfl <;> simp_all

theorem p2_wheel_true_descendant_b_strictly_in_disk (radius rotation : ℝ)
    (i : ℕ) (positive : Bool) (n : ℕ) (tri : Triangle) (hr : radius ≠ 0)
    (hd : DescendantAt (fun x => p2Children x inverseGoldenRatio) (n + 1)
      (p2WheelTriangle radius rotation i positive) tri)
    (ht : tri.kind = true) : squaredDistance tri.b wheelOrigin < radius ^ 2 := by
  cases hd with
  | next hp hc =>
    have hb := (p2_wheel_descendant_circle_vertex_inherited radius rotation i positive n _ hp).1
    have hn := descendant_nondegenerate (p2_wheel_nondegenerate radius rotation i positive hr)
      (fun p c hn hc => p2_step_nondegenerate p c inverseGoldenRatio
        inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hn hc) hp
    exact p2_true_child_b_strictly_in_wheel_disk _ _ radius inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hb hn hc ht

theorem p2_circle_seam_partner_ordered (radius rotation : ℝ) (i : ℕ) (positive : Bool)
    (n : ℕ) (left right : Triangle) (hr : radius ≠ 0)
    (hd : DescendantAt (fun x => p2Children x inverseGoldenRatio) (n + 1)
      (p2WheelTriangle radius rotation i positive) right)
    (ht : left.kind = true) (hcircle : squaredDistance left.c wheelOrigin = radius ^ 2)
    (hs : SameUnorderedSeam left right) : SameOrderedSeam left right := by
  have hkind : right.kind = true := by simpa [ht] using hs.1.symm
  have hinside := p2_wheel_true_descendant_b_strictly_in_disk radius rotation i positive n
    right hr hd hkind
  rcases hs with ⟨hk, h | h⟩
  · exact ⟨hk, h.1, h.2⟩
  · rw [h.2] at hcircle
    linarith

theorem triangle_determinant_squared_distances (a b c : Point) :
    4 * (triangleDeterminant a b c) ^ 2 =
      4 * squaredDistance a b * squaredDistance a c -
        (squaredDistance a b + squaredDistance a c - squaredDistance b c) ^ 2 := by
  simp [triangleDeterminant, squaredDistance]
  ring

theorem same_side_equidistant_points_eq {a d b c : Point}
    (hab : squaredDistance a b = squaredDistance d b)
    (hac : squaredDistance a c = squaredDistance d c)
    (hpos : 0 < triangleDeterminant a b c)
    (hpos' : 0 < triangleDeterminant d b c) : a = d := by
  have ha := triangle_determinant_squared_distances a b c
  have hd := triangle_determinant_squared_distances d b c
  rw [← hab, ← hac] at hd
  have he : triangleDeterminant a b c = triangleDeterminant d b c := by nlinarith
  have hdot : (a.x - d.x) * (b.x - c.x) + (a.y - d.y) * (b.y - c.y) = 0 := by
    simp [squaredDistance] at hab hac
    nlinarith
  have hcross : (a.x - d.x) * (b.y - c.y) - (a.y - d.y) * (b.x - c.x) = 0 := by
    simp [triangleDeterminant] at he
    nlinarith
  have hbc : 0 < squaredDistance b c := by
    apply squaredDistance_pos_of_ne
    intro h
    subst c
    simp [triangleDeterminant] at hpos
  have hident : ((a.x - d.x) ^ 2 + (a.y - d.y) ^ 2) * squaredDistance b c =
      ((a.x - d.x) * (b.x - c.x) + (a.y - d.y) * (b.y - c.y)) ^ 2 +
      ((a.x - d.x) * (b.y - c.y) - (a.y - d.y) * (b.x - c.x)) ^ 2 := by
    simp [squaredDistance]
    ring
  rw [hdot, hcross] at hident
  have hp : ((a.x - d.x) ^ 2 + (a.y - d.y) ^ 2) * squaredDistance b c = 0 := by
    nlinarith [hident]
  have hz : (a.x - d.x) ^ 2 + (a.y - d.y) ^ 2 = 0 :=
    (mul_eq_zero.mp hp).resolve_right (ne_of_gt hbc)
  have hx : a.x = d.x := by nlinarith [sq_nonneg (a.x - d.x), sq_nonneg (a.y - d.y)]
  have hy : a.y = d.y := by nlinarith [sq_nonneg (a.x - d.x), sq_nonneg (a.y - d.y)]
  cases a; cases d; simp_all

theorem same_sign_equidistant_points_eq {a d b c : Point}
    (hab : squaredDistance a b = squaredDistance d b)
    (hac : squaredDistance a c = squaredDistance d c)
    (hside : 0 < triangleDeterminant a b c * triangleDeterminant d b c) : a = d := by
  rcases mul_pos_iff.mp hside with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · exact same_side_equidistant_points_eq hab hac ha hd
  · apply same_side_equidistant_points_eq hac hab
    · rw [triangle_determinant_swap]
      linarith
    · rw [triangle_determinant_swap]
      linarith

theorem p2_same_side_ordered_seam_eq (left right : Triangle) (scale t : ℝ)
    (hl : P2ScaleShape left scale t) (hr : P2ScaleShape right scale t)
    (hs : SameOrderedSeam left right)
    (hside : 0 < triangleDeterminant left.a left.b left.c *
      triangleDeterminant right.a left.b left.c) : left = right := by
  rcases hs with ⟨hk, hb, hc⟩
  have hab : squaredDistance left.a left.b = squaredDistance right.a left.b := by
    rw [hb]
    unfold P2ScaleShape at hl hr
    rw [hk] at hl
    split at hr <;> simp_all
  have hac : squaredDistance left.a left.c = squaredDistance right.a left.c := by
    rw [hc]
    unfold P2ScaleShape at hl hr
    rw [hk] at hl
    split at hr <;> simp_all
  have ha := same_sign_equidistant_points_eq hab hac hside
  cases left; cases right; simp_all

theorem p2_wheel_circle_same_side_seam_eq (radius rotation : ℝ) (n i j : ℕ)
    (positive negative : Bool) (left right : Triangle) (hr : radius ≠ 0)
    (hl : DescendantAt (fun x => p2Children x inverseGoldenRatio) (n + 1)
      (p2WheelTriangle radius rotation i positive) left)
    (hright : DescendantAt (fun x => p2Children x inverseGoldenRatio) (n + 1)
      (p2WheelTriangle radius rotation j negative) right)
    (ht : left.kind = true) (hcircle : squaredDistance left.c wheelOrigin = radius ^ 2)
    (hs : SameUnorderedSeam left right)
    (hside : 0 < triangleDeterminant left.a left.b left.c *
      triangleDeterminant right.a left.b left.c) : left = right := by
  have hordered := p2_circle_seam_partner_ordered radius rotation j negative n left right hr
    hright ht hcircle hs
  have hlshape := p2_descendant_scale_shape _ radius (n + 1) left
    (p2_wheel_seed_scale_shape radius rotation i positive) hl
  have hrshape := p2_descendant_scale_shape _ radius (n + 1) right
    (p2_wheel_seed_scale_shape radius rotation j negative) hright
  exact p2_same_side_ordered_seam_eq left right _ inverseGoldenRatio hlshape hrshape hordered hside

theorem p2_wheel_circle_support_excludes_distinct_partner (radius rotation : ℝ)
    (n i j : ℕ) (positive negative : Bool) (left right : Triangle) (hr : radius ≠ 0)
    (hl : DescendantAt (fun x => p2Children x inverseGoldenRatio) (n + 1)
      (p2WheelTriangle radius rotation i positive) left)
    (hright : DescendantAt (fun x => p2Children x inverseGoldenRatio) (n + 1)
      (p2WheelTriangle radius rotation j negative) right)
    (ht : left.kind = true) (hcircle : squaredDistance left.c wheelOrigin = radius ^ 2)
    (hs : SameUnorderedSeam left right)
    (hsupport : 0 ≤ triangleDeterminant left.a left.b left.c *
      triangleDeterminant right.a left.b left.c) : left = right := by
  have hordered := p2_circle_seam_partner_ordered radius rotation j negative n left right hr
    hright ht hcircle hs
  have hleft := descendant_nondegenerate (p2_wheel_nondegenerate radius rotation i positive hr)
    (fun p c hn hc => p2_step_nondegenerate p c inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hn hc) hl
  have hright' := descendant_nondegenerate (p2_wheel_nondegenerate radius rotation j negative hr)
    (fun p c hn hc => p2_step_nondegenerate p c inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hn hc) hright
  have hright_ne : triangleDeterminant right.a left.b left.c ≠ 0 := by
    rw [hordered.2.1, hordered.2.2]
    exact hright'
  have hside : 0 < triangleDeterminant left.a left.b left.c *
      triangleDeterminant right.a left.b left.c :=
    lt_of_le_of_ne hsupport (Ne.symm (mul_ne_zero hleft hright_ne))
  exact p2_wheel_circle_same_side_seam_eq radius rotation n i j positive negative left right hr
    hl hright ht hcircle hs hside

def TriangleInHalfPlane (line1 line2 : Point) (tri : Triangle) : Prop :=
  0 ≤ triangleDeterminant tri.a line1 line2 ∧
    0 ≤ triangleDeterminant tri.b line1 line2 ∧
    0 ≤ triangleDeterminant tri.c line1 line2

theorem lerp_in_half_plane (a d b c : Point) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (ha : 0 ≤ triangleDeterminant a b c) (hd : 0 ≤ triangleDeterminant d b c) :
    0 ≤ triangleDeterminant (lerp a d t) b c := by
  have he : triangleDeterminant (lerp a d t) b c =
      (1 - t) * triangleDeterminant a b c + t * triangleDeterminant d b c := by
    simp [triangleDeterminant, lerp]
    ring
  rw [he]
  positivity

theorem p2_child_in_half_plane (line1 line2 : Point) (tri child : Triangle) (t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hd : TriangleInHalfPlane line1 line2 tri)
    (hc : child ∈ p2Children tri t) : TriangleInHalfPlane line1 line2 child := by
  obtain ⟨ha, hb, hc'⟩ := hd
  have hab := lerp_in_half_plane tri.a tri.b line1 line2 t ht₀ ht₁ ha hb
  have hbc := lerp_in_half_plane tri.b tri.c line1 line2 t ht₀ ht₁ hb hc'
  have hca := lerp_in_half_plane tri.c tri.a line1 line2 t ht₀ ht₁ hc' ha
  cases tri with
  | mk kind a b c =>
    cases kind <;> simp only [p2Children, Bool.true_eq_false, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    all_goals rcases hc with rfl | rfl | rfl <;> simp_all [TriangleInHalfPlane]

theorem p3_child_in_half_plane (line1 line2 : Point) (tri child : Triangle) (t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hd : TriangleInHalfPlane line1 line2 tri)
    (hc : child ∈ p3Children tri t) : TriangleInHalfPlane line1 line2 child := by
  obtain ⟨ha, hb, hc'⟩ := hd
  have hab := lerp_in_half_plane tri.a tri.b line1 line2 t ht₀ ht₁ ha hb
  have hba := lerp_in_half_plane tri.b tri.a line1 line2 t ht₀ ht₁ hb ha
  have hbc := lerp_in_half_plane tri.b tri.c line1 line2 t ht₀ ht₁ hb hc'
  cases tri with
  | mk kind a b c =>
    cases kind <;> simp only [p3Children, Bool.true_eq_false, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    all_goals rcases hc with rfl | rfl | rfl <;> simp_all [TriangleInHalfPlane]

theorem descendant_in_half_plane (step : Triangle → List Triangle)
    (line1 line2 : Point) (root child : Triangle) (n : ℕ)
    (hroot : TriangleInHalfPlane line1 line2 root)
    (hstep : ∀ a b, TriangleInHalfPlane line1 line2 a → b ∈ step a →
      TriangleInHalfPlane line1 line2 b) (hd : DescendantAt step n root child) :
    TriangleInHalfPlane line1 line2 child := by
  induction hd with
  | zero => exact hroot
  | next hp hc ih => exact hstep _ _ (ih hroot) hc

theorem p2_wheel_descendant_in_half_plane (line1 line2 : Point) (radius rotation : ℝ)
    (i : ℕ) (positive : Bool) (n : ℕ) (tri : Triangle)
    (hroot : TriangleInHalfPlane line1 line2 (p2WheelTriangle radius rotation i positive))
    (hd : DescendantAt (fun x => p2Children x inverseGoldenRatio) n
      (p2WheelTriangle radius rotation i positive) tri) :
    TriangleInHalfPlane line1 line2 tri :=
  descendant_in_half_plane _ line1 line2 _ _ n hroot
    (fun a b ha hb => p2_child_in_half_plane line1 line2 a b inverseGoldenRatio
      (le_of_lt inverse_golden_ratio_range.1) (le_of_lt inverse_golden_ratio_range.2) ha hb) hd

theorem p3_wheel_descendant_in_half_plane (line1 line2 : Point) (radius rotation : ℝ)
    (i : ℕ) (n : ℕ) (tri : Triangle)
    (hroot : TriangleInHalfPlane line1 line2 (p3WheelTriangle radius rotation i))
    (hd : DescendantAt (fun x => p3Children x inverseGoldenRatio) n
      (p3WheelTriangle radius rotation i) tri) :
    TriangleInHalfPlane line1 line2 tri :=
  descendant_in_half_plane _ line1 line2 _ _ n hroot
    (fun a b ha hb => p3_child_in_half_plane line1 line2 a b inverseGoldenRatio
      (le_of_lt inverse_golden_ratio_range.1) (le_of_lt inverse_golden_ratio_range.2) ha hb) hd

theorem p2_wheel_supported_circle_seam_has_no_distinct_partner (radius rotation : ℝ)
    (n i j : ℕ) (positive negative : Bool) (left right : Triangle) (hr : radius ≠ 0)
    (hi : i < 5) (hj : j < 5)
    (hl : DescendantAt (fun x => p2Children x inverseGoldenRatio) (n + 1)
      (p2WheelTriangle radius rotation i positive) left)
    (hright : DescendantAt (fun x => p2Children x inverseGoldenRatio) (n + 1)
      (p2WheelTriangle radius rotation j negative) right)
    (ht : left.kind = true) (hcircle : squaredDistance left.c wheelOrigin = radius ^ 2)
    (hs : SameUnorderedSeam left right)
    (hsupport : (∀ k s, k < 5 → TriangleInHalfPlane left.b left.c
      (p2WheelTriangle radius rotation k s)) ∨
      (∀ k s, k < 5 → TriangleInHalfPlane left.c left.b
      (p2WheelTriangle radius rotation k s))) : left = right := by
  apply p2_wheel_circle_support_excludes_distinct_partner radius rotation n i j positive negative
    left right hr hl hright ht hcircle hs
  rcases hsupport with h | h
  · have hl' := (p2_wheel_descendant_in_half_plane left.b left.c radius rotation i positive
      (n + 1) left (h i positive hi) hl).1
    have hr' := (p2_wheel_descendant_in_half_plane left.b left.c radius rotation j negative
      (n + 1) right (h j negative hj) hright).1
    exact mul_nonneg hl' hr'
  · have hl' := (p2_wheel_descendant_in_half_plane left.c left.b radius rotation i positive
      (n + 1) left (h i positive hi) hl).1
    have hr' := (p2_wheel_descendant_in_half_plane left.c left.b radius rotation j negative
      (n + 1) right (h j negative hj) hright).1
    rw [triangle_determinant_swap] at hl' hr'
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

def p2BoundaryHalf (root : Triangle) (t : ℝ) : Triangle :=
  ⟨true, lerp root.a (lerp root.b root.c t) t, lerp root.c root.a t, root.a⟩

theorem p2_boundary_half_descendant (root : Triangle) (t : ℝ) (hk : root.kind = false) :
    DescendantAt (fun x => p2Children x t) 2 root (p2BoundaryHalf root t) := by
  let parent : Triangle := ⟨false, root.c, root.a, lerp root.b root.c t⟩
  apply DescendantAt.next (parent := parent)
  · apply DescendantAt.next (parent := root)
    · exact DescendantAt.zero root
    · simp [p2Children, hk, parent]
  · simp [p2Children, parent, p2BoundaryHalf]

theorem p2_wheel_boundary_half_properties (radius rotation : ℝ) (i : ℕ) (positive : Bool) :
    let root := p2WheelTriangle radius rotation i positive
    let left := p2BoundaryHalf root inverseGoldenRatio
    DescendantAt (fun x => p2Children x inverseGoldenRatio) 2 root left ∧
      left.kind = true ∧ squaredDistance left.c wheelOrigin = radius ^ 2 := by
  dsimp
  refine ⟨p2_boundary_half_descendant _ _ ?_, rfl, ?_⟩
  · simp [p2WheelTriangle]
  · simp [p2BoundaryHalf, p2WheelTriangle, wheel_ray_squared_distance_origin]

theorem triangle_determinant_lerp_line (p a b : Point) (t : ℝ) :
    triangleDeterminant p (lerp a b t) b = (1 - t) * triangleDeterminant p a b := by
  simp [triangleDeterminant, lerp]
  ring

theorem half_plane_subsegment (a b : Point) (t : ℝ) (ht : t ≤ 1) (tri : Triangle)
    (h : TriangleInHalfPlane a b tri) : TriangleInHalfPlane (lerp a b t) b tri := by
  obtain ⟨ha, hb, hc⟩ := h
  simp only [TriangleInHalfPlane, triangle_determinant_lerp_line]
  exact ⟨mul_nonneg (by linarith) ha, mul_nonneg (by linarith) hb,
    mul_nonneg (by linarith) hc⟩

theorem half_plane_subsegment_reverse (a b : Point) (t : ℝ) (ht : t ≤ 1) (tri : Triangle)
    (h : TriangleInHalfPlane b a tri) : TriangleInHalfPlane b (lerp a b t) tri := by
  obtain ⟨ha, hb, hc⟩ := h
  have he (p : Point) : triangleDeterminant p b (lerp a b t) =
      (1 - t) * triangleDeterminant p b a := by
    simp [triangleDeterminant, lerp]
    ring
  simp only [TriangleInHalfPlane, he]
  exact ⟨mul_nonneg (by linarith) ha, mul_nonneg (by linarith) hb,
    mul_nonneg (by linarith) hc⟩

theorem p2_wheel_boundary_half_partner_conditional (radius rotation : ℝ)
    (i j : ℕ) (positive negative : Bool) (right : Triangle) (hr : radius ≠ 0)
    (hi : i < 5) (hj : j < 5)
    (hright : DescendantAt (fun x => p2Children x inverseGoldenRatio) 2
      (p2WheelTriangle radius rotation j negative) right)
    (hs : SameUnorderedSeam (p2BoundaryHalf (p2WheelTriangle radius rotation i positive)
      inverseGoldenRatio) right)
    (hsupport : (∀ k s, k < 5 → TriangleInHalfPlane
      (p2WheelTriangle radius rotation i positive).c (p2WheelTriangle radius rotation i positive).a
      (p2WheelTriangle radius rotation k s)) ∨
      (∀ k s, k < 5 → TriangleInHalfPlane
      (p2WheelTriangle radius rotation i positive).a (p2WheelTriangle radius rotation i positive).c
      (p2WheelTriangle radius rotation k s))) :
    p2BoundaryHalf (p2WheelTriangle radius rotation i positive) inverseGoldenRatio = right := by
  have hleft := p2_wheel_boundary_half_properties radius rotation i positive
  apply p2_wheel_supported_circle_seam_has_no_distinct_partner radius rotation 1 i j positive negative
    _ right hr hi hj hleft.1 hright hleft.2.1 hleft.2.2 hs
  rcases hsupport with h | h
  · left
    intro k s hk
    exact half_plane_subsegment _ _ inverseGoldenRatio (le_of_lt inverse_golden_ratio_range.2)
      _ (h k s hk)
  · right
    intro k s hk
    exact half_plane_subsegment_reverse _ _ inverseGoldenRatio
      (le_of_lt inverse_golden_ratio_range.2) _ (h k s hk)

theorem wheel_outer_cos_bound (x : ℝ) (hlo : Real.pi / 5 ≤ x)
    (hhi : x ≤ 2 * Real.pi) :
    Real.cos (x - Real.pi / 10) ≤ Real.cos (Real.pi / 10) := by
  have hp := Real.pi_pos
  by_cases h : x - Real.pi / 10 ≤ Real.pi
  · apply Real.cos_le_cos_of_nonneg_of_le_pi <;> linarith
  · have hc := Real.cos_le_cos_of_nonneg_of_le_pi
      (x := Real.pi / 10) (y := 2 * Real.pi - (x - Real.pi / 10))
      (by linarith) (by linarith) (by linarith)
    rw [Real.cos_two_pi_sub] at hc
    exact hc

theorem wheel_outer_ray_determinant (x : ℝ) :
    triangleDeterminant (wheelRay 1 x) (wheelRay 1 (Real.pi / 5)) (wheelRay 1 0) =
      2 * Real.sin (Real.pi / 10) *
        (Real.cos (x - Real.pi / 10) - Real.cos (Real.pi / 10)) := by
  have hs := Real.sin_two_mul (Real.pi / 10)
  have hc := Real.cos_two_mul (Real.pi / 10)
  have he : 2 * (Real.pi / 10) = Real.pi / 5 := by ring
  rw [he] at hs hc
  rw [Real.cos_sub]
  simp only [triangleDeterminant, wheelRay, one_mul, Real.cos_zero, Real.sin_zero,
    sub_zero, mul_zero]
  rw [hs, hc]
  have h := congrArg (fun z : ℝ => z * Real.sin x) (Real.sin_sq_add_cos_sq (Real.pi / 10))
  nlinarith [h]

theorem wheel_outer_ray_in_half_plane (x : ℝ) (hlo : Real.pi / 5 ≤ x)
    (hhi : x ≤ 2 * Real.pi) :
    0 ≤ triangleDeterminant (wheelRay 1 x) (wheelRay 1 0) (wheelRay 1 (Real.pi / 5)) := by
  rw [triangle_determinant_swap, wheel_outer_ray_determinant]
  have hp := Real.pi_pos
  have hs : 0 ≤ Real.sin (Real.pi / 10) :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hb := wheel_outer_cos_bound x hlo hhi
  have hm := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs)
    (sub_nonpos.mpr hb)
  linarith

theorem wheel_outer_zero_ray_in_half_plane :
    0 ≤ triangleDeterminant (wheelRay 1 0) (wheelRay 1 0) (wheelRay 1 (Real.pi / 5)) := by
  have he : triangleDeterminant (wheelRay 1 0) (wheelRay 1 0) (wheelRay 1 (Real.pi / 5)) = 0 := by
    simp [triangleDeterminant]
    ring
  rw [he]

theorem wheel_outer_origin_in_half_plane :
    0 ≤ triangleDeterminant wheelOrigin (wheelRay 1 0) (wheelRay 1 (Real.pi / 5)) := by
  have hs : 0 ≤ Real.sin (Real.pi / 5) :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  simp only [wheelOrigin, wheelRay, one_mul, Real.cos_zero, Real.sin_zero, triangleDeterminant]
  nlinarith

theorem wheel_outer_negative_ray_in_half_plane :
    0 ≤ triangleDeterminant (wheelRay 1 (-(Real.pi / 5))) (wheelRay 1 0)
      (wheelRay 1 (Real.pi / 5)) := by
  have he : wheelRay 1 (-(Real.pi / 5)) = wheelRay 1 (9 * Real.pi / 5) := by
    have he' : (9 : ℝ) * Real.pi / 5 = -(Real.pi / 5) + 2 * Real.pi := by ring
    rw [he']
    simp [wheelRay, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [he]
  exact wheel_outer_ray_in_half_plane _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem p2_wheel_seeds_inside_first_outer_edge (i : ℕ) (positive : Bool) (hi : i < 5) :
    TriangleInHalfPlane (wheelRay 1 0) (wheelRay 1 (Real.pi / 5))
      (p2WheelTriangle 1 0 i positive) := by
  unfold p2WheelTriangle TriangleInHalfPlane
  dsimp
  refine ⟨?_, wheel_outer_origin_in_half_plane, ?_⟩
  · by_cases hz : i = 0
    · subst i
      simpa using wheel_outer_zero_ray_in_half_plane
    · have h₁ : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      have h₄ : (i : ℝ) ≤ 4 := by exact_mod_cast (show i ≤ 4 by omega)
      have ha := mul_nonneg (sub_nonneg.mpr h₁) (le_of_lt Real.pi_pos)
      have hb := mul_nonneg (sub_nonneg.mpr h₄) (le_of_lt Real.pi_pos)
      apply wheel_outer_ray_in_half_plane <;> nlinarith [Real.pi_pos]
  · by_cases hz : i = 0
    · subst i
      cases positive
      · simpa using wheel_outer_negative_ray_in_half_plane
      · simpa using wheel_outer_ray_in_half_plane (Real.pi / 5) (le_refl _)
          (by linarith [Real.pi_pos])
    · have h₁ : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      have h₄ : (i : ℝ) ≤ 4 := by exact_mod_cast (show i ≤ 4 by omega)
      have ha := mul_nonneg (sub_nonneg.mpr h₁) (le_of_lt Real.pi_pos)
      have hb := mul_nonneg (sub_nonneg.mpr h₄) (le_of_lt Real.pi_pos)
      cases positive <;> simp only [Bool.false_eq_true, reduceIte]
      all_goals apply wheel_outer_ray_in_half_plane <;> nlinarith [Real.pi_pos]

theorem p2_wheel_second_level_has_unmatched_half :
    ∃ left ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelIndices.map (fun k => p2WheelTriangle 1 0 k.1 k.2)) 2,
      ∀ right ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
        (p2WheelIndices.map (fun k => p2WheelTriangle 1 0 k.1 k.2)) 2,
        SameUnorderedSeam left right → left = right := by
  let root := p2WheelTriangle 1 0 0 true
  let left := p2BoundaryHalf root inverseGoldenRatio
  have hroot : root ∈ p2WheelIndices.map (fun k => p2WheelTriangle 1 0 k.1 k.2) := by
    apply List.mem_map.mpr
    exact ⟨(0, true), by decide, rfl⟩
  refine ⟨left, (mem_triangleLevels _ _ _ _).mpr ⟨root, hroot, ?_⟩, ?_⟩
  · exact (p2_wheel_boundary_half_properties 1 0 0 true).1
  · intro right hright hs
    obtain ⟨other, ho, hd⟩ := (mem_triangleLevels _ _ 2 right).mp hright
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho
    have hb := p2_wheel_index_bound hk
    apply p2_wheel_boundary_half_partner_conditional 1 0 0 k.1 true k.2 right (by norm_num)
      (by norm_num) hb hd hs
    right
    intro j s hj
    simpa [p2WheelTriangle] using p2_wheel_seeds_inside_first_outer_edge j s hj

end TessellaProofs
