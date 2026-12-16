module

public import Tessella.Proofs.Tilings.Penrose.Substitution.WheelSeams


/-!
# Tessella.Proofs.Tilings.Penrose.Substitution.WheelScale

* **Assurance tier:** Exact model (Mathlib proof).
* **Proof boundary:** Proves properties of the exact mathematical model under standard axioms; does not verify host {name}`Float` pruning or rendering.
-/

@[expose] public section

namespace Tessella.Proofs

theorem inverse_golden_ratio_squared : inverseGoldenRatio ^ 2 + inverseGoldenRatio = 1 := by
  have he : inverseGoldenRatio = goldenRatio - 1 := golden_ratio_properties.2.2.2
  rw [he]
  nlinarith [golden_ratio_properties.2.2.1]

theorem squaredDistance_symmetric (a b : ℂ) :
    squaredDistance a b = squaredDistance b a :=
  squaredDistance_comm a b

theorem squaredDistance_lerp_left (a b c : ℂ) (t : ℝ) :
    squaredDistance (lineMap a b t) c =
      (1 - t) * squaredDistance a c + t * squaredDistance b c -
        t * (1 - t) * squaredDistance a b := by
  simp [squaredDistance_eq, lineMap]
  ring

theorem squaredDistance_lerp_right (a b c : ℂ) (t : ℝ) :
    squaredDistance c (lineMap a b t) =
      (1 - t) * squaredDistance a c + t * squaredDistance b c -
        t * (1 - t) * squaredDistance a b := by
  rw [squaredDistance_symmetric]
  exact squaredDistance_lerp_left a b c t

theorem squaredDistance_lerps_adjacent (a b c : ℂ) (t : ℝ) :
    squaredDistance (lineMap b c t) (lineMap a b t) =
      (1 - t) * (1 - 2 * t) * squaredDistance a b +
        t * (2 * t - 1) * squaredDistance b c + t * (1 - t) * squaredDistance a c := by
  simp [squaredDistance_eq, lineMap]
  ring

theorem squaredDistance_lerps_adjacent_reverse (a b c : ℂ) (t : ℝ) :
    squaredDistance (lineMap a b t) (lineMap b c t) =
      (1 - t) * (1 - 2 * t) * squaredDistance a b +
        t * (2 * t - 1) * squaredDistance b c + t * (1 - t) * squaredDistance a c := by
  rw [squaredDistance_symmetric]
  exact squaredDistance_lerps_adjacent a b c t

theorem squaredDistance_lerps_common (a b c : ℂ) (t : ℝ) :
    squaredDistance (lineMap a b t) (lineMap a c t) = t ^ 2 * squaredDistance b c := by
  simp [squaredDistance_eq, lineMap]
  ring

def P2ScaleShape (tri : Triangle) (scale t : ℝ) : Prop :=
  if tri.kind then
    squaredDistance tri.a tri.b = (t * scale) ^ 2 ∧
      squaredDistance tri.b tri.c = (t * scale) ^ 2 ∧ squaredDistance tri.a tri.c = scale ^ 2
  else
    squaredDistance tri.a tri.b = scale ^ 2 ∧ squaredDistance tri.b tri.c = scale ^ 2 ∧
      squaredDistance tri.a tri.c = (t * scale) ^ 2

def P3ScaleShape (tri : Triangle) (scale t : ℝ) : Prop :=
  squaredDistance tri.a tri.b = scale ^ 2 ∧ squaredDistance tri.a tri.c = scale ^ 2 ∧
    squaredDistance tri.b tri.c =
      (if tri.kind then ((1 + t) * scale) ^ 2 else (t * scale) ^ 2)

set_option linter.unusedSimpArgs false in
theorem p2_scale_shape_step (tri child : Triangle) (scale t : ℝ)
    (ht : t ^ 2 + t = 1) (htri : P2ScaleShape tri scale t)
    (hc : child ∈ p2Children tri t) : P2ScaleShape child (t * scale) t := by
  cases tri with
  | mk kind a b c =>
    cases kind with
    | false =>
      simp only [P2ScaleShape] at htri
      rcases htri with ⟨h₁, h₂, h₃⟩
      have h₄ : squaredDistance b a = scale ^ 2 := by rw [squaredDistance_symmetric, h₁]
      have h₅ : squaredDistance c b = scale ^ 2 := by rw [squaredDistance_symmetric, h₂]
      have h₆ : squaredDistance c a = (t * scale) ^ 2 := by rw [squaredDistance_symmetric, h₃]
      have ht₁ := congrArg (fun z : ℝ => z * scale ^ 2) ht
      have ht₂ := congrArg (fun z : ℝ => z * t * scale ^ 2) ht
      have ht₃ := congrArg (fun z : ℝ => z * t ^ 2 * scale ^ 2) ht
      have ht₄ := congrArg (fun z : ℝ => z * t ^ 3 * scale ^ 2) ht
      simp only [p2Children, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      all_goals simp only [P2ScaleShape, ↓reduceIte]
      all_goals refine ⟨?_, ?_, ?_⟩
      all_goals simp only [squaredDistance_lerps_adjacent, squaredDistance_lerps_adjacent_reverse,
        squaredDistance_lerp_left, squaredDistance_lerp_right, squaredDistance_self,
        h₁, h₂, h₃, h₄, h₅, h₆, mul_zero, add_zero, zero_add]
      all_goals grind
    | true =>
      simp only [P2ScaleShape] at htri
      rcases htri with ⟨h₁, h₂, h₃⟩
      have h₄ : squaredDistance b a = (t * scale) ^ 2 := by rw [squaredDistance_symmetric, h₁]
      have h₅ : squaredDistance c b = (t * scale) ^ 2 := by rw [squaredDistance_symmetric, h₂]
      have h₆ : squaredDistance c a = scale ^ 2 := by rw [squaredDistance_symmetric, h₃]
      have ht₁ := congrArg (fun z : ℝ => z * scale ^ 2) ht
      have ht₂ := congrArg (fun z : ℝ => z * t * scale ^ 2) ht
      have ht₃ := congrArg (fun z : ℝ => z * t ^ 2 * scale ^ 2) ht
      have ht₄ := congrArg (fun z : ℝ => z * t ^ 3 * scale ^ 2) ht
      simp only [p2Children, Bool.true_eq_false, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      all_goals simp only [P2ScaleShape, ↓reduceIte]
      all_goals refine ⟨?_, ?_, ?_⟩
      all_goals simp only [squaredDistance_lerp_left, squaredDistance_lerp_right, squaredDistance_self,
        h₁, h₂, h₃, h₄, h₅, h₆, mul_zero, add_zero, zero_add]
      all_goals grind

set_option linter.unusedSimpArgs false in
theorem p3_scale_shape_step (tri child : Triangle) (scale t : ℝ)
    (ht : t ^ 2 + t = 1) (htri : P3ScaleShape tri scale t)
    (hc : child ∈ p3Children tri t) : P3ScaleShape child (t * scale) t := by
  cases tri with
  | mk kind a b c =>
    cases kind with
    | false =>
      simp only [P3ScaleShape, Bool.false_eq_true, ↓reduceIte] at htri
      rcases htri with ⟨h₁, h₂, h₃⟩
      have h₄ : squaredDistance b a = scale ^ 2 := by rw [squaredDistance_symmetric, h₁]
      have h₅ : squaredDistance c a = scale ^ 2 := by rw [squaredDistance_symmetric, h₂]
      have h₆ : squaredDistance c b = (t * scale) ^ 2 := by rw [squaredDistance_symmetric, h₃]
      have ht₁ := congrArg (fun z : ℝ => z * scale ^ 2) ht
      have ht₂ := congrArg (fun z : ℝ => z * t * scale ^ 2) ht
      have ht₃ := congrArg (fun z : ℝ => z * t ^ 2 * scale ^ 2) ht
      have ht₄ := congrArg (fun z : ℝ => z * t ^ 3 * scale ^ 2) ht
      simp only [p3Children, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      all_goals simp only [P3ScaleShape, ↓reduceIte]
      all_goals refine ⟨?_, ?_, ?_⟩
      all_goals simp only [squaredDistance_lerps_common, squaredDistance_lerp_left,
        squaredDistance_lerp_right, squaredDistance_self,
        h₁, h₂, h₃, h₄, h₅, h₆, mul_zero, add_zero, zero_add]
      all_goals grind
    | true =>
      simp only [P3ScaleShape, ↓reduceIte] at htri
      rcases htri with ⟨h₁, h₂, h₃⟩
      have h₄ : squaredDistance b a = scale ^ 2 := by rw [squaredDistance_symmetric, h₁]
      have h₅ : squaredDistance c a = scale ^ 2 := by rw [squaredDistance_symmetric, h₂]
      have h₆ : squaredDistance c b = ((1 + t) * scale) ^ 2 := by rw [squaredDistance_symmetric, h₃]
      have ht₁ := congrArg (fun z : ℝ => z * scale ^ 2) ht
      have ht₂ := congrArg (fun z : ℝ => z * t * scale ^ 2) ht
      have ht₃ := congrArg (fun z : ℝ => z * t ^ 2 * scale ^ 2) ht
      have ht₄ := congrArg (fun z : ℝ => z * t ^ 3 * scale ^ 2) ht
      simp only [p3Children, Bool.true_eq_false, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      all_goals simp only [P3ScaleShape, ↓reduceIte]
      all_goals refine ⟨?_, ?_, ?_⟩
      all_goals simp only [squaredDistance_lerps_common, squaredDistance_lerp_left,
        squaredDistance_lerp_right, squaredDistance_self,
        h₁, h₂, h₃, h₄, h₅, h₆, mul_zero, add_zero, zero_add]
      all_goals grind

theorem wheel_chord_factor : 2 * (1 - Real.cos (Real.pi / 5)) = inverseGoldenRatio ^ 2 := by
  rw [Real.cos_pi_div_five]
  have he : inverseGoldenRatio = goldenRatio - 1 := golden_ratio_properties.2.2.2
  have hphi : goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  nlinarith [inverse_golden_ratio_squared]

theorem p2_wheel_seed_scale_shape (radius rotation : ℝ) (i : ℕ) (positive : Bool) :
    P2ScaleShape (p2WheelTriangle radius rotation i positive) radius inverseGoldenRatio := by
  let axis := (2 * Real.pi * (i : ℝ)) / 5 + rotation
  have hnorm1 : squaredDistance (wheelRay radius axis) wheelOrigin = radius ^ 2 :=
    wheel_ray_squared_distance_origin radius axis
  have hnorm2 (angle : ℝ) : squaredDistance wheelOrigin (wheelRay radius angle) = radius ^ 2 := by
    rw [squaredDistance_symmetric]
    exact wheel_ray_squared_distance_origin radius angle
  have hc := congrArg (fun x : ℝ => x * radius ^ 2) wheel_chord_factor
  cases positive
  · change squaredDistance (wheelRay radius axis) wheelOrigin = radius ^ 2 ∧
        squaredDistance wheelOrigin (wheelRay radius (axis + -(Real.pi / 5))) = radius ^ 2 ∧
        squaredDistance (wheelRay radius axis) (wheelRay radius (axis + -(Real.pi / 5))) =
          (inverseGoldenRatio * radius) ^ 2
    refine ⟨hnorm1, hnorm2 _, ?_⟩
    rw [wheel_ray_chord_squared]
    have he : axis - (axis + -(Real.pi / 5)) = Real.pi / 5 := by ring
    rw [he]
    nlinarith
  · change squaredDistance (wheelRay radius axis) wheelOrigin = radius ^ 2 ∧
        squaredDistance wheelOrigin (wheelRay radius (axis + Real.pi / 5)) = radius ^ 2 ∧
        squaredDistance (wheelRay radius axis) (wheelRay radius (axis + Real.pi / 5)) =
          (inverseGoldenRatio * radius) ^ 2
    refine ⟨hnorm1, hnorm2 _, ?_⟩
    rw [wheel_ray_chord_squared]
    have he : axis - (axis + Real.pi / 5) = -(Real.pi / 5) := by ring
    rw [he, Real.cos_neg]
    nlinarith

theorem p3_wheel_seed_scale_shape (radius rotation : ℝ) (i : ℕ) :
    P3ScaleShape (p3WheelTriangle radius rotation i) radius inverseGoldenRatio := by
  let minus := ((2 * (i : ℝ) - 1) * Real.pi) / 10 + rotation
  let plus := ((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation
  have hnorm (angle : ℝ) : squaredDistance wheelOrigin (wheelRay radius angle) = radius ^ 2 := by
    rw [squaredDistance_symmetric]
    exact wheel_ray_squared_distance_origin radius angle
  have hdiff : plus - minus = Real.pi / 5 := by dsimp [plus, minus]; ring
  have hc := congrArg (fun x : ℝ => x * radius ^ 2) wheel_chord_factor
  have hab : squaredDistance (wheelRay radius plus) (wheelRay radius minus) =
      (inverseGoldenRatio * radius) ^ 2 := by
    rw [wheel_ray_chord_squared, hdiff]
    nlinarith
  have hba : squaredDistance (wheelRay radius minus) (wheelRay radius plus) =
      (inverseGoldenRatio * radius) ^ 2 := by
    rw [squaredDistance_symmetric]
    exact hab
  by_cases he : i % 2 = 0
  · simp only [P3ScaleShape, p3WheelTriangle, he, ↓reduceIte]
    exact ⟨hnorm _, hnorm _, hab⟩
  · simp only [P3ScaleShape, p3WheelTriangle, he, ↓reduceIte]
    exact ⟨hnorm _, hnorm _, hba⟩

theorem p2_descendant_scale_shape (root : Triangle) (radius : ℝ) (n : ℕ) (tri : Triangle)
    (hroot : P2ScaleShape root radius inverseGoldenRatio)
    (hdesc : DescendantAt (fun x => p2Children x inverseGoldenRatio) n root tri) :
    P2ScaleShape tri (radius * inverseGoldenRatio ^ n) inverseGoldenRatio := by
  induction hdesc with
  | zero => simpa using hroot
  | @next n root parent child hd hc ih =>
    have h := p2_scale_shape_step parent child (radius * inverseGoldenRatio ^ n)
      inverseGoldenRatio inverse_golden_ratio_squared (ih hroot) hc
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

theorem p3_descendant_scale_shape (root : Triangle) (radius : ℝ) (n : ℕ) (tri : Triangle)
    (hroot : P3ScaleShape root radius inverseGoldenRatio)
    (hdesc : DescendantAt (fun x => p3Children x inverseGoldenRatio) n root tri) :
    P3ScaleShape tri (radius * inverseGoldenRatio ^ n) inverseGoldenRatio := by
  induction hdesc with
  | zero => simpa using hroot
  | @next n root parent child hd hc ih =>
    have h := p3_scale_shape_step parent child (radius * inverseGoldenRatio ^ n)
      inverseGoldenRatio inverse_golden_ratio_squared (ih hroot) hc
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

theorem p2_scale_shape_seam_distance_bound (tri : Triangle) (scale : ℝ)
    (h : P2ScaleShape tri scale inverseGoldenRatio) :
    squaredDistance tri.a tri.b ≤ (2 * scale) ^ 2 ∧
      squaredDistance tri.c tri.b ≤ (2 * scale) ^ 2 := by
  have ht₀ := inverse_golden_ratio_range.1
  have ht₁ := inverse_golden_ratio_range.2
  have hb : inverseGoldenRatio ^ 2 ≤ 4 := by nlinarith
  have hb' := mul_le_mul_of_nonneg_right hb (sq_nonneg scale)
  cases hk : tri.kind <;> simp only [P2ScaleShape, hk, ↓reduceIte] at h
  all_goals rcases h with ⟨h₁, h₂, h₃⟩
  all_goals rw [squaredDistance_symmetric tri.c tri.b, h₁, h₂]
  all_goals constructor <;> nlinarith [sq_nonneg scale]

theorem p3_scale_shape_seam_distance_bound (tri : Triangle) (scale : ℝ)
    (h : P3ScaleShape tri scale inverseGoldenRatio) :
    squaredDistance tri.a tri.b ≤ (2 * scale) ^ 2 ∧
      squaredDistance tri.c tri.b ≤ (2 * scale) ^ 2 := by
  have ht₀ := inverse_golden_ratio_range.1
  have ht₁ := inverse_golden_ratio_range.2
  have hb : (1 + inverseGoldenRatio) ^ 2 ≤ 4 := by nlinarith
  have hb' := mul_le_mul_of_nonneg_right hb (sq_nonneg scale)
  have hc : inverseGoldenRatio ^ 2 ≤ 4 := by nlinarith
  have hc' := mul_le_mul_of_nonneg_right hc (sq_nonneg scale)
  cases hk : tri.kind <;> simp only [P3ScaleShape, hk, Bool.false_eq_true, ↓reduceIte] at h
  all_goals rcases h with ⟨h₁, h₂, h₃⟩
  all_goals rw [squaredDistance_symmetric tri.c tri.b, h₁, h₃]
  all_goals constructor <;> nlinarith [sq_nonneg scale]

theorem golden_ratio_mul_inverse : goldenRatio * inverseGoldenRatio = 1 := by
  have hn : goldenRatio ≠ 0 := ne_of_gt (lt_trans zero_lt_one golden_ratio_properties.1)
  unfold inverseGoldenRatio
  field_simp

theorem wheel_final_scale (edge : ℝ) (n : ℕ) :
    (edge * goldenRatio ^ n) * inverseGoldenRatio ^ n = edge := by
  rw [mul_assoc, ← mul_pow, golden_ratio_mul_inverse]
  simp

theorem squaredDistance_in_vertex_box (p q : ℂ) (margin : ℝ) (hm : 0 ≤ margin)
    (hd : squaredDistance p q ≤ margin ^ 2) :
    InBox p ⟨q.re - margin, q.im - margin, q.re + margin, q.im + margin⟩ := by
  simp only [squaredDistance_eq] at hd
  simp only [InBox]
  have hx : (p.re - q.re) ^ 2 ≤ margin ^ 2 := by nlinarith [sq_nonneg (p.im - q.im)]
  have hy : (p.im - q.im) ^ 2 ≤ margin ^ 2 := by nlinarith [sq_nonneg (p.re - q.re)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p.re - q.re + margin),
    sq_nonneg (p.re - q.re - margin), sq_nonneg (p.im - q.im + margin),
    sq_nonneg (p.im - q.im - margin)]

theorem same_seam_pair_survives_distance_halo
    {step : Triangle → List Triangle} {margin : ℝ} {root other visible partner : Triangle}
    {target : Box} {n : ℕ} {p : ℂ} (hm : 0 ≤ margin)
    (hstep : ∀ parent, TriangleInBox parent (triangleBoundingBox parent) →
      ∀ child ∈ step parent, TriangleInBox child (triangleBoundingBox parent))
    (hv : DescendantAt step n root visible) (hw : DescendantAt step n other partner)
    (ha : squaredDistance visible.a visible.b ≤ margin ^ 2)
    (hc : squaredDistance visible.c visible.b ≤ margin ^ 2)
    (hpbox : InBox p (triangleBoundingBox visible)) (htarget : InBox p target)
    (hs : SameUnorderedSeam visible partner) :
    DescendantAt (prunedChildren step (ExpandBox target margin)) n root visible ∧
      DescendantAt (prunedChildren step (ExpandBox target margin)) n other partner := by
  let box : Box := ⟨visible.b.re - margin, visible.b.im - margin,
    visible.b.re + margin, visible.b.im + margin⟩
  have hb : InBox visible.b box := by simp [InBox, box]; exact hm
  have hbox : TriangleInBox visible box :=
    ⟨squaredDistance_in_vertex_box _ _ _ hm ha, hb, squaredDistance_in_vertex_box _ _ _ hm hc⟩
  have hpoint : InBox p box := triangle_bounding_box_subset hbox hpbox
  have htarget' : InBox p (ExpandBox target margin) := by
    simp only [InBox] at htarget
    simp only [InBox, ExpandBox]
    rcases htarget with ⟨hx₀, hx₁, hy₀, hy₁⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hhalo : InBox visible.b (ExpandBox target margin) := by
    simp only [InBox, box] at hpoint
    simp only [InBox] at htarget
    simp only [InBox, ExpandBox]
    rcases hpoint with ⟨px₀, px₁, py₀, py₁⟩
    rcases htarget with ⟨tx₀, tx₁, ty₀, ty₁⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hshared : visible.b = partner.b ∨ visible.b = partner.c := by
    rcases hs.2 with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hpartnerbox : InBox visible.b (triangleBoundingBox partner) := by
    rcases hshared with h | h
    · rw [h]
      exact (triangle_in_bounding_box partner).2.1
    · rw [h]
      exact (triangle_in_bounding_box partner).2.2
  exact ⟨pruned_descendant_of_common_box_point hstep hv htarget' hpbox,
    pruned_descendant_of_common_box_point hstep hw hhalo hpartnerbox⟩

theorem p2_wheel_same_seam_pair_survives_edge_halo
    (edge rotation margin : ℝ) (target : Box) (n i j : ℕ) (positive sign : Bool)
    (visible partner : Triangle) (p : ℂ) (hedge : 0 ≤ edge) (hmargin : 2 * edge ≤ margin)
    (hv : DescendantAt (fun tri => p2Children tri inverseGoldenRatio) n
      (p2WheelTriangle (edge * goldenRatio ^ n) rotation i positive) visible)
    (hw : DescendantAt (fun tri => p2Children tri inverseGoldenRatio) n
      (p2WheelTriangle (edge * goldenRatio ^ n) rotation j sign) partner)
    (hp : InBox p (triangleBoundingBox visible)) (htarget : InBox p target)
    (hs : SameUnorderedSeam visible partner) :
    DescendantAt (prunedChildren (fun tri => p2Children tri inverseGoldenRatio)
      (ExpandBox target margin)) n (p2WheelTriangle (edge * goldenRatio ^ n) rotation i positive) visible ∧
    DescendantAt (prunedChildren (fun tri => p2Children tri inverseGoldenRatio)
      (ExpandBox target margin)) n (p2WheelTriangle (edge * goldenRatio ^ n) rotation j sign) partner := by
  have hshape := p2_descendant_scale_shape _ _ n visible
    (p2_wheel_seed_scale_shape (edge * goldenRatio ^ n) rotation i positive) hv
  rw [wheel_final_scale] at hshape
  obtain ⟨ha, hc⟩ := p2_scale_shape_seam_distance_bound visible edge hshape
  have hm : 0 ≤ margin := by linarith
  have hsq : (2 * edge) ^ 2 ≤ margin ^ 2 := by nlinarith
  exact same_seam_pair_survives_distance_halo hm
    (fun _ hp => p2_children_in_box hp (le_of_lt inverse_golden_ratio_range.1)
      (le_of_lt inverse_golden_ratio_range.2)) hv hw (le_trans ha hsq) (le_trans hc hsq)
    hp htarget hs

theorem p3_wheel_same_seam_pair_survives_edge_halo
    (edge rotation margin : ℝ) (target : Box) (n i j : ℕ) (visible partner : Triangle)
    (p : ℂ) (hedge : 0 ≤ edge) (hmargin : 2 * edge ≤ margin)
    (hv : DescendantAt (fun tri => p3Children tri inverseGoldenRatio) n
      (p3WheelTriangle (edge * goldenRatio ^ n) rotation i) visible)
    (hw : DescendantAt (fun tri => p3Children tri inverseGoldenRatio) n
      (p3WheelTriangle (edge * goldenRatio ^ n) rotation j) partner)
    (hp : InBox p (triangleBoundingBox visible)) (htarget : InBox p target)
    (hs : SameUnorderedSeam visible partner) :
    DescendantAt (prunedChildren (fun tri => p3Children tri inverseGoldenRatio)
      (ExpandBox target margin)) n (p3WheelTriangle (edge * goldenRatio ^ n) rotation i) visible ∧
    DescendantAt (prunedChildren (fun tri => p3Children tri inverseGoldenRatio)
      (ExpandBox target margin)) n (p3WheelTriangle (edge * goldenRatio ^ n) rotation j) partner := by
  have hshape := p3_descendant_scale_shape _ _ n visible
    (p3_wheel_seed_scale_shape (edge * goldenRatio ^ n) rotation i) hv
  rw [wheel_final_scale] at hshape
  obtain ⟨ha, hc⟩ := p3_scale_shape_seam_distance_bound visible edge hshape
  have hm : 0 ≤ margin := by linarith
  have hsq : (2 * edge) ^ 2 ≤ margin ^ 2 := by nlinarith
  exact same_seam_pair_survives_distance_halo hm
    (fun _ hp => p3_children_in_box hp (le_of_lt inverse_golden_ratio_range.1)
      (le_of_lt inverse_golden_ratio_range.2)) hv hw (le_trans ha hsq) (le_trans hc hsq)
    hp htarget hs

theorem p2_wheel_same_seam_pair_survives_three_edge_halo
    (edge rotation : ℝ) (target : Box) (n i j : ℕ) (positive sign : Bool)
    (visible partner : Triangle) (hedge : 0 ≤ edge) (htarget : ValidBox target)
    (hv : DescendantAt (fun tri => p2Children tri inverseGoldenRatio) n
      (p2WheelTriangle (edge * goldenRatio ^ n) rotation i positive) visible)
    (hw : DescendantAt (fun tri => p2Children tri inverseGoldenRatio) n
      (p2WheelTriangle (edge * goldenRatio ^ n) rotation j sign) partner)
    (hmeet : ¬ BoxesDisjoint (triangleBoundingBox visible) target)
    (hs : SameUnorderedSeam visible partner) :
    DescendantAt (prunedChildren (fun tri => p2Children tri inverseGoldenRatio)
      (ExpandBox target (3 * edge))) n (p2WheelTriangle (edge * goldenRatio ^ n) rotation i positive)
        visible ∧
    DescendantAt (prunedChildren (fun tri => p2Children tri inverseGoldenRatio)
      (ExpandBox target (3 * edge))) n (p2WheelTriangle (edge * goldenRatio ^ n) rotation j sign)
        partner := by
  obtain ⟨p, hp, ht⟩ :=
    nondisjoint_boxes_have_common_point (triangle_bounding_box_valid visible) htarget hmeet
  exact p2_wheel_same_seam_pair_survives_edge_halo edge rotation (3 * edge) target n i j
    positive sign visible partner p hedge (by linarith) hv hw hp ht hs

theorem p3_wheel_same_seam_pair_survives_three_edge_halo
    (edge rotation : ℝ) (target : Box) (n i j : ℕ) (visible partner : Triangle)
    (hedge : 0 ≤ edge) (htarget : ValidBox target)
    (hv : DescendantAt (fun tri => p3Children tri inverseGoldenRatio) n
      (p3WheelTriangle (edge * goldenRatio ^ n) rotation i) visible)
    (hw : DescendantAt (fun tri => p3Children tri inverseGoldenRatio) n
      (p3WheelTriangle (edge * goldenRatio ^ n) rotation j) partner)
    (hmeet : ¬ BoxesDisjoint (triangleBoundingBox visible) target)
    (hs : SameUnorderedSeam visible partner) :
    DescendantAt (prunedChildren (fun tri => p3Children tri inverseGoldenRatio)
      (ExpandBox target (3 * edge))) n (p3WheelTriangle (edge * goldenRatio ^ n) rotation i)
        visible ∧
    DescendantAt (prunedChildren (fun tri => p3Children tri inverseGoldenRatio)
      (ExpandBox target (3 * edge))) n (p3WheelTriangle (edge * goldenRatio ^ n) rotation j)
        partner := by
  obtain ⟨p, hp, ht⟩ :=
    nondisjoint_boxes_have_common_point (triangle_bounding_box_valid visible) htarget hmeet
  exact p3_wheel_same_seam_pair_survives_edge_halo edge rotation (3 * edge) target n i j
    visible partner p hedge (by linarith) hv hw hp ht hs

theorem p2_wheel_first_level_visible_pair_survives_three_edge_halo
    (edge rotation : ℝ) (target : Box) (i : ℕ) (positive : Bool) (visible : Triangle)
    (hedge : 0 < edge) (htarget : ValidBox target) (hi : i < 5)
    (hv : visible ∈ p2Children (p2WheelTriangle (edge * goldenRatio ^ 1) rotation i positive)
      inverseGoldenRatio)
    (hmeet : ¬ BoxesDisjoint (triangleBoundingBox visible) target) :
    ∃ (j : ℕ) (sign : Bool) (partner : Triangle), j < 5 ∧ visible ≠ partner ∧
      SameUnorderedSeam visible partner ∧
      DescendantAt (prunedChildren (fun tri => p2Children tri inverseGoldenRatio)
        (ExpandBox target (3 * edge))) 1
        (p2WheelTriangle (edge * goldenRatio ^ 1) rotation i positive) visible ∧
      DescendantAt (prunedChildren (fun tri => p2Children tri inverseGoldenRatio)
        (ExpandBox target (3 * edge))) 1
        (p2WheelTriangle (edge * goldenRatio ^ 1) rotation j sign) partner ∧
      ∀ k otherSign other, k < 5 →
        other ∈ p2Children (p2WheelTriangle (edge * goldenRatio ^ 1) rotation k otherSign)
          inverseGoldenRatio →
        visible ≠ other → SameUnorderedSeam visible other →
          j = k ∧ sign = otherSign ∧ partner = other := by
  have hr : 0 < edge * goldenRatio ^ 1 :=
    mul_pos hedge (pow_pos (lt_trans zero_lt_one golden_ratio_properties.1) _)
  obtain ⟨j, sign, partner, hj, hm, hne, hs, hu⟩ :=
    p2_wheel_first_level_has_unique_unordered_seam_partner (edge * goldenRatio ^ 1) rotation
      inverseGoldenRatio i positive hi (ne_of_gt hr) inverse_golden_ratio_range.1
      inverse_golden_ratio_range.2 visible hv
  have hvs : DescendantAt (fun tri => p2Children tri inverseGoldenRatio) 1
      (p2WheelTriangle (edge * goldenRatio ^ 1) rotation i positive) visible := .next (.zero _) hv
  have hps : DescendantAt (fun tri => p2Children tri inverseGoldenRatio) 1
      (p2WheelTriangle (edge * goldenRatio ^ 1) rotation j sign) partner := .next (.zero _) hm
  obtain ⟨hv', hp'⟩ := p2_wheel_same_seam_pair_survives_three_edge_halo edge rotation
    target 1 i j positive sign visible partner (le_of_lt hedge) htarget hvs hps hmeet hs
  exact ⟨j, sign, partner, hj, hne, hs, hv', hp', hu⟩

theorem p3_wheel_first_level_visible_pair_survives_three_edge_halo
    (edge rotation : ℝ) (target : Box) (i : ℕ) (visible : Triangle)
    (hedge : 0 < edge) (htarget : ValidBox target) (hi : i < 10)
    (hv : visible ∈ p3Children (p3WheelTriangle (edge * goldenRatio ^ 1) rotation i)
      inverseGoldenRatio)
    (hmeet : ¬ BoxesDisjoint (triangleBoundingBox visible) target) :
    ∃ (j : ℕ) (partner : Triangle), j < 10 ∧ i ≠ j ∧ visible ≠ partner ∧
      SameUnorderedSeam visible partner ∧
      DescendantAt (prunedChildren (fun tri => p3Children tri inverseGoldenRatio)
        (ExpandBox target (3 * edge))) 1
        (p3WheelTriangle (edge * goldenRatio ^ 1) rotation i) visible ∧
      DescendantAt (prunedChildren (fun tri => p3Children tri inverseGoldenRatio)
        (ExpandBox target (3 * edge))) 1
        (p3WheelTriangle (edge * goldenRatio ^ 1) rotation j) partner ∧
      ∀ k other, k < 10 →
        other ∈ p3Children (p3WheelTriangle (edge * goldenRatio ^ 1) rotation k)
          inverseGoldenRatio →
        visible ≠ other → SameUnorderedSeam visible other → j = k ∧ partner = other := by
  have hr : 0 < edge * goldenRatio ^ 1 :=
    mul_pos hedge (pow_pos (lt_trans zero_lt_one golden_ratio_properties.1) _)
  obtain ⟨j, partner, hj, hij, hm, hne, hs, hu⟩ :=
    p3_wheel_first_level_has_unique_unordered_seam_partner (edge * goldenRatio ^ 1) rotation
      inverseGoldenRatio i hi (ne_of_gt hr) inverse_golden_ratio_range.1
      inverse_golden_ratio_range.2 visible hv
  have hvs : DescendantAt (fun tri => p3Children tri inverseGoldenRatio) 1
      (p3WheelTriangle (edge * goldenRatio ^ 1) rotation i) visible := .next (.zero _) hv
  have hps : DescendantAt (fun tri => p3Children tri inverseGoldenRatio) 1
      (p3WheelTriangle (edge * goldenRatio ^ 1) rotation j) partner := .next (.zero _) hm
  obtain ⟨hv', hp'⟩ := p3_wheel_same_seam_pair_survives_three_edge_halo edge rotation
    target 1 i j visible partner (le_of_lt hedge) htarget hvs hps hmeet hs
  exact ⟨j, partner, hj, hij, hne, hs, hv', hp', hu⟩

end Tessella.Proofs
