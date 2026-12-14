module

public import TessellaProofs.Penrose.Wheel

@[expose] public section

namespace TessellaProofs

noncomputable def rotatePoint (angle : ℝ) (p : Point) : Point :=
  ⟨Real.cos angle * p.x - Real.sin angle * p.y,
    Real.sin angle * p.x + Real.cos angle * p.y⟩

def translatePoint (center p : Point) : Point := ⟨center.x + p.x, center.y + p.y⟩

theorem rotate_preserves_signed_area (angle : ℝ) (a b c : Point) :
    twiceSignedArea (rotatePoint angle a) (rotatePoint angle b) (rotatePoint angle c) =
      twiceSignedArea a b c := by
  have h : Real.sin angle ^ 2 + Real.cos angle ^ 2 = 1 := Real.sin_sq_add_cos_sq angle
  have hid : twiceSignedArea (rotatePoint angle a) (rotatePoint angle b) (rotatePoint angle c) =
      (Real.sin angle ^ 2 + Real.cos angle ^ 2) * twiceSignedArea a b c := by
    simp only [twiceSignedArea, cross, subtract, rotatePoint]
    ring
  rw [hid, h, one_mul]

theorem translate_preserves_signed_area (center a b c : Point) :
    twiceSignedArea (translatePoint center a) (translatePoint center b)
      (translatePoint center c) = twiceSignedArea a b c := by
  simp only [twiceSignedArea, cross, subtract, translatePoint]
  ring

theorem rotate_preserves_squared_distance (angle : ℝ) (a b : Point) :
    squaredDistance (rotatePoint angle a) (rotatePoint angle b) = squaredDistance a b := by
  have h : Real.sin angle ^ 2 + Real.cos angle ^ 2 = 1 := Real.sin_sq_add_cos_sq angle
  have hid : squaredDistance (rotatePoint angle a) (rotatePoint angle b) =
      (Real.sin angle ^ 2 + Real.cos angle ^ 2) * squaredDistance a b := by
    simp only [squaredDistance, rotatePoint]
    ring
  rw [hid, h, one_mul]

theorem translate_preserves_squared_distance (center a b : Point) :
    squaredDistance (translatePoint center a) (translatePoint center b) =
      squaredDistance a b := by
  simp only [squaredDistance, translatePoint]
  ring

theorem wheel_ray_rotate (radius angle rotation : ℝ) :
    wheelRay radius (angle + rotation) = rotatePoint rotation (wheelRay radius angle) := by
  simp [wheelRay, rotatePoint, Real.cos_add, Real.sin_add]
  constructor <;> ring

noncomputable def p1PentVertex (center : Point) (size rotation : ℝ) (k : ℕ) : Point :=
  let radius := size / (2 * Real.sin (Real.pi / 5))
  translatePoint center (wheelRay radius ((2 * (k : ℝ)) * (Real.pi / 5) + rotation))

noncomputable def p1PentOutline (center : Point) (size rotation : ℝ) : List Point :=
  (List.range 5).map (p1PentVertex center size rotation)

theorem p1_pent_edge_squared (center : Point) (size angle : ℝ) :
    let radius := size / (2 * Real.sin (Real.pi / 5))
    squaredDistance (translatePoint center (wheelRay radius angle))
      (translatePoint center (wheelRay radius (angle + 2 * (Real.pi / 5)))) = size ^ 2 := by
  dsimp only
  rw [translate_preserves_squared_distance, wheel_ray_chord_squared]
  have he : angle - (angle + 2 * (Real.pi / 5)) = -(2 * (Real.pi / 5)) := by ring
  rw [he, Real.cos_neg, Real.cos_two_mul]
  have hid := Real.sin_sq_add_cos_sq (Real.pi / 5)
  have hsin := sin_pi_div_five_ne_zero
  field_simp
  nlinarith [hid]

theorem p1_pent_indexed_edge_squared (center : Point) (size rotation : ℝ) (k : ℕ) :
    squaredDistance (p1PentVertex center size rotation k)
      (p1PentVertex center size rotation (k + 1)) = size ^ 2 := by
  have h := p1_pent_edge_squared center size (2 * (k : ℝ) * (Real.pi / 5) + rotation)
  dsimp [p1PentVertex] at ⊢
  dsimp only at h
  have heq : 2 * (k : ℝ) * (Real.pi / 5) + rotation + 2 * (Real.pi / 5) =
      2 * ((k + 1 : ℕ) : ℝ) * (Real.pi / 5) + rotation := by push_cast; ring
  simpa only [heq] using h

theorem p1_pent_vertex_periodic (center : Point) (size rotation : ℝ) (k : ℕ) :
    p1PentVertex center size rotation (k + 5) = p1PentVertex center size rotation k := by
  have heq : 2 * ((k + 5 : ℕ) : ℝ) * (Real.pi / 5) + rotation =
      (2 * (k : ℝ) * (Real.pi / 5) + rotation) + 2 * Real.pi := by push_cast; ring
  simp only [p1PentVertex, heq, wheelRay, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem p1_pent_outline_edges (center : Point) (size rotation : ℝ) (k : ℕ) (hk : k < 5)
    (hsize : size ≠ 0) :
    ∃ a b, (p1PentOutline center size rotation)[k]? = some a ∧
      (p1PentOutline center size rotation)[(k + 1) % 5]? = some b ∧
      a ≠ b ∧ squaredDistance a b = size ^ 2 := by
  have hv (j : ℕ) (hj : j < 5) :
      (p1PentOutline center size rotation)[j]? = some (p1PentVertex center size rotation j) := by
    simp [p1PentOutline, hj]
  have hlen : squaredDistance (p1PentVertex center size rotation k)
      (p1PentVertex center size rotation ((k + 1) % 5)) = size ^ 2 := by
    by_cases h : k = 4
    · subst k
      have hp : p1PentVertex center size rotation 5 = p1PentVertex center size rotation 0 := by
        simpa using p1_pent_vertex_periodic center size rotation 0
      simpa [hp] using p1_pent_indexed_edge_squared center size rotation 4
    · have hm : (k + 1) % 5 = k + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      exact p1_pent_indexed_edge_squared center size rotation k
  exact ⟨p1PentVertex center size rotation k, p1PentVertex center size rotation ((k + 1) % 5),
    hv k hk, hv _ (Nat.mod_lt _ (by decide)),
    ne_of_squaredDistance_ne_zero (hlen.symm ▸ pow_ne_zero 2 hsize), hlen⟩

noncomputable def p1DiamondOutline (center : Point) (size rotation : ℝ) : List Point :=
  let long := size * Real.cos (Real.pi / 10)
  let short := size * Real.sin (Real.pi / 10)
  [translatePoint center (wheelRay long rotation),
    translatePoint center (wheelRay short (Real.pi / 2 + rotation)),
    translatePoint center (wheelRay long (Real.pi + rotation)),
    translatePoint center (wheelRay short (3 * Real.pi / 2 + rotation))]

theorem p1_diamond_outline_rotated (center : Point) (size rotation : ℝ) :
    p1DiamondOutline center size rotation =
      let long := size * Real.cos (Real.pi / 10)
      let short := size * Real.sin (Real.pi / 10)
      [⟨long, 0⟩, ⟨0, short⟩, ⟨-long, 0⟩, ⟨0, -short⟩].map
        (fun p => translatePoint center (rotatePoint rotation p)) := by
  have hw (r : ℝ) : wheelRay r (3 * Real.pi / 2) = ⟨0, -r⟩ := by
    have he : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
    simp [wheelRay, he, Real.sin_add, Real.cos_add]
  have h0 (r : ℝ) : wheelRay r rotation = rotatePoint rotation ⟨r, 0⟩ := by
    simpa [wheelRay] using wheel_ray_rotate r 0 rotation
  simp only [p1DiamondOutline, List.map_cons, List.map_nil]
  rw [h0, wheel_ray_rotate, wheel_ray_rotate, wheel_ray_rotate, hw]
  simp [wheelRay]

theorem p1_diamond_outline_edges (center : Point) (size rotation : ℝ) (k : ℕ) (hk : k < 4)
    (hsize : size ≠ 0) :
    ∃ a b, (p1DiamondOutline center size rotation)[k]? = some a ∧
      (p1DiamondOutline center size rotation)[(k + 1) % 4]? = some b ∧
      a ≠ b ∧ squaredDistance a b = size ^ 2 := by
  have mk {a b : Point} (h : squaredDistance a b = size ^ 2) :
      a ≠ b ∧ squaredDistance a b = size ^ 2 :=
    ⟨ne_of_squaredDistance_ne_zero (h.symm ▸ pow_ne_zero 2 hsize), h⟩
  rw [p1_diamond_outline_rotated]
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Nat.reduceMod, Option.some.injEq] <;>
    refine ⟨_, _, rfl, rfl, mk ?_⟩ <;>
    rw [translate_preserves_squared_distance, rotate_preserves_squared_distance] <;>
    simp only [squaredDistance] <;> nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 10)]

noncomputable def p1StarTip (radius angle : ℝ) : Point :=
  wheelRay (goldenRatio * radius) angle

noncomputable def p1StarNotch (radius angle : ℝ) : Point :=
  wheelRay (radius / goldenRatio) angle

theorem p1_star_edge_factor :
    goldenRatio ^ 2 + (1 / goldenRatio) ^ 2 - 2 * Real.cos (Real.pi / 5) =
      4 * (Real.sin (Real.pi / 5)) ^ 2 := by
  obtain ⟨_, _, hphi2, hinv⟩ := golden_ratio_properties
  have hcos : Real.cos (Real.pi / 5) = goldenRatio / 2 := by
    rw [Real.cos_pi_div_five]
    unfold goldenRatio
    ring
  have htrig := Real.sin_sq_add_cos_sq (Real.pi / 5)
  rw [hinv, hcos]
  rw [hcos] at htrig
  nlinarith [hphi2, htrig]

theorem p1_star_edge_squared_origin (radius : ℝ) :
    squaredDistance (p1StarTip radius 0) (p1StarNotch radius (Real.pi / 5)) =
      radius ^ 2 * (4 * Real.sin (Real.pi / 5) ^ 2) := by
  have hnz : goldenRatio ≠ 0 :=
    ne_of_gt (lt_trans zero_lt_one golden_ratio_properties.1)
  have hid : squaredDistance (p1StarTip radius 0) (p1StarNotch radius (Real.pi / 5)) =
      radius ^ 2 *
        (goldenRatio ^ 2 + (1 / goldenRatio) ^ 2 - 2 * Real.cos (Real.pi / 5)) := by
    simp only [squaredDistance, p1StarTip, p1StarNotch, wheelRay,
      Real.cos_zero, Real.sin_zero, mul_zero, mul_one]
    have htrig := Real.sin_sq_add_cos_sq (Real.pi / 5)
    field_simp
    nlinarith [htrig]
  rw [hid, p1_star_edge_factor]

/-- The first tip-to-notch edge has the requested length, for any pose. -/
theorem p1_star_edge_squared (center : Point) (size rotation : ℝ) :
    let radius := size / (2 * Real.sin (Real.pi / 5))
    squaredDistance (translatePoint center (p1StarTip radius rotation))
      (translatePoint center (p1StarNotch radius (Real.pi / 5 + rotation))) = size ^ 2 := by
  dsimp only
  rw [translate_preserves_squared_distance]
  let radius := size / (2 * Real.sin (Real.pi / 5))
  have h₀ : p1StarTip radius rotation = rotatePoint rotation (p1StarTip radius 0) := by
    simpa [p1StarTip] using wheel_ray_rotate (goldenRatio * radius) 0 rotation
  have h₁ : p1StarNotch radius (Real.pi / 5 + rotation) =
      rotatePoint rotation (p1StarNotch radius (Real.pi / 5)) :=
    wheel_ray_rotate (radius / goldenRatio) _ _
  change squaredDistance (p1StarTip radius rotation)
    (p1StarNotch radius (Real.pi / 5 + rotation)) = size ^ 2
  rw [h₀, h₁, rotate_preserves_squared_distance, p1_star_edge_squared_origin]
  dsimp [radius]
  have hsin := sin_pi_div_five_ne_zero
  field_simp
  ring

theorem wheel_ray_reflect_squared_distance (r s a b : ℝ) :
    squaredDistance (wheelRay r (-a)) (wheelRay s (-b)) =
      squaredDistance (wheelRay r a) (wheelRay s b) := by
  simp only [squaredDistance, wheelRay, Real.cos_neg, Real.sin_neg]
  ring

theorem p1_star_next_edge_squared_origin (radius : ℝ) :
    squaredDistance (p1StarTip radius (2 * (Real.pi / 5)))
      (p1StarNotch radius (Real.pi / 5)) =
      radius ^ 2 * (4 * Real.sin (Real.pi / 5) ^ 2) := by
  have h₀ : p1StarTip radius (2 * (Real.pi / 5)) =
      rotatePoint (2 * (Real.pi / 5)) (p1StarTip radius 0) := by
    simpa [p1StarTip] using
      wheel_ray_rotate (goldenRatio * radius) 0 (2 * (Real.pi / 5))
  have h₁ : p1StarNotch radius (Real.pi / 5) =
      rotatePoint (2 * (Real.pi / 5)) (p1StarNotch radius (-(Real.pi / 5))) := by
    have heq : -(Real.pi / 5) + 2 * (Real.pi / 5) = Real.pi / 5 := by ring
    simpa [p1StarNotch, heq] using
      wheel_ray_rotate (radius / goldenRatio) (-(Real.pi / 5)) (2 * (Real.pi / 5))
  rw [h₀, h₁, rotate_preserves_squared_distance]
  have h₂ : squaredDistance (p1StarTip radius 0) (p1StarNotch radius (-(Real.pi / 5))) =
      squaredDistance (p1StarTip radius 0) (p1StarNotch radius (Real.pi / 5)) := by
    simpa [p1StarTip, p1StarNotch] using
      wheel_ray_reflect_squared_distance (goldenRatio * radius) (radius / goldenRatio)
        0 (Real.pi / 5)
  rw [h₂, p1_star_edge_squared_origin]

theorem p1_star_next_edge_squared (center : Point) (size rotation : ℝ) :
    let radius := size / (2 * Real.sin (Real.pi / 5))
    squaredDistance
      (translatePoint center (p1StarTip radius (2 * (Real.pi / 5) + rotation)))
      (translatePoint center (p1StarNotch radius (Real.pi / 5 + rotation))) = size ^ 2 := by
  dsimp only
  rw [translate_preserves_squared_distance]
  let radius := size / (2 * Real.sin (Real.pi / 5))
  have h₀ : p1StarTip radius (2 * (Real.pi / 5) + rotation) =
      rotatePoint rotation (p1StarTip radius (2 * (Real.pi / 5))) :=
    wheel_ray_rotate (goldenRatio * radius) _ _
  have h₁ : p1StarNotch radius (Real.pi / 5 + rotation) =
      rotatePoint rotation (p1StarNotch radius (Real.pi / 5)) :=
    wheel_ray_rotate (radius / goldenRatio) _ _
  change squaredDistance (p1StarTip radius (2 * (Real.pi / 5) + rotation))
    (p1StarNotch radius (Real.pi / 5 + rotation)) = size ^ 2
  rw [h₀, h₁, rotate_preserves_squared_distance, p1_star_next_edge_squared_origin]
  dsimp [radius]
  have hsin := sin_pi_div_five_ne_zero
  field_simp
  ring

theorem p1_star_notch_signed_area (radius : ℝ) :
    twiceSignedArea (p1StarTip radius 0) (p1StarNotch radius (Real.pi / 5))
      (p1StarTip radius (2 * (Real.pi / 5))) =
    2 * (goldenRatio * radius) * Real.sin (Real.pi / 5) *
      (radius / goldenRatio - (goldenRatio * radius) * Real.cos (Real.pi / 5)) := by
  simp only [p1StarTip, p1StarNotch, wheelRay, twiceSignedArea, cross, subtract,
    Real.cos_zero, Real.sin_zero, mul_one, mul_zero, Real.cos_two_mul, Real.sin_two_mul]
  ring

theorem p1_star_notch_turn_negative_origin (radius : ℝ) (hr : 0 < radius) :
    twiceSignedArea (p1StarTip radius 0) (p1StarNotch radius (Real.pi / 5))
      (p1StarTip radius (2 * (Real.pi / 5))) < 0 := by
  obtain ⟨hphi, hphi3, hphi2, hinv⟩ := golden_ratio_properties
  have hdiv : radius / goldenRatio = radius * (goldenRatio - 1) := by
    rw [div_eq_mul_inv]
    have heq : goldenRatio⁻¹ = goldenRatio - 1 := by simpa [one_div] using hinv
    rw [heq]
  have hcos : Real.cos (Real.pi / 5) = goldenRatio / 2 := by
    rw [Real.cos_pi_div_five]
    unfold goldenRatio
    ring
  have hmul : (goldenRatio * radius) * (goldenRatio / 2) =
      radius * (goldenRatio + 1) / 2 := by
    calc
      _ = radius * goldenRatio ^ 2 / 2 := by ring
      _ = _ := by rw [hphi2]
  have hneg : radius / goldenRatio -
      (goldenRatio * radius) * Real.cos (Real.pi / 5) < 0 := by
    rw [hdiv, hcos, hmul]
    have h := mul_pos hr (sub_pos.mpr hphi3)
    nlinarith
  have hsin : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [p1_star_notch_signed_area]
  exact mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (by norm_num) (mul_pos (lt_trans zero_lt_one hphi) hr)) hsin) hneg

theorem p1_star_notch_turn_negative (center : Point) (radius rotation : ℝ)
    (hr : 0 < radius) :
    twiceSignedArea (translatePoint center (p1StarTip radius rotation))
      (translatePoint center (p1StarNotch radius (Real.pi / 5 + rotation)))
      (translatePoint center (p1StarTip radius (2 * (Real.pi / 5) + rotation))) < 0 := by
  rw [translate_preserves_signed_area]
  have h₀ : p1StarTip radius rotation = rotatePoint rotation (p1StarTip radius 0) := by
    simpa [p1StarTip] using wheel_ray_rotate (goldenRatio * radius) 0 rotation
  have h₁ : p1StarNotch radius (Real.pi / 5 + rotation) =
      rotatePoint rotation (p1StarNotch radius (Real.pi / 5)) :=
    wheel_ray_rotate (radius / goldenRatio) _ _
  have h₂ : p1StarTip radius (2 * (Real.pi / 5) + rotation) =
      rotatePoint rotation (p1StarTip radius (2 * (Real.pi / 5))) :=
    wheel_ray_rotate (goldenRatio * radius) _ _
  rw [h₀, h₁, h₂, rotate_preserves_signed_area]
  exact p1_star_notch_turn_negative_origin radius hr

theorem p1_star_tip_turn_positive_origin (radius : ℝ) (hr : 0 < radius) :
    0 < twiceSignedArea (p1StarNotch radius (-(Real.pi / 5))) (p1StarTip radius 0)
      (p1StarNotch radius (Real.pi / 5)) := by
  have hphi : 1 < goldenRatio := golden_ratio_properties.1
  have hphi₀ : 0 < goldenRatio := lt_trans zero_lt_one hphi
  have hcos : Real.cos (Real.pi / 5) = goldenRatio / 2 := by
    rw [Real.cos_pi_div_five]
    unfold goldenRatio
    ring
  have hmul : radius / goldenRatio * (goldenRatio / 2) = radius / 2 := by
    have hnz : goldenRatio ≠ 0 := ne_of_gt hphi₀
    field_simp
  have hpos : 0 < goldenRatio * radius -
      (radius / goldenRatio) * Real.cos (Real.pi / 5) := by
    rw [hcos, hmul]
    have h := mul_pos hr (sub_pos.mpr hphi)
    nlinarith
  have hsin : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hid : twiceSignedArea (p1StarNotch radius (-(Real.pi / 5))) (p1StarTip radius 0)
      (p1StarNotch radius (Real.pi / 5)) =
      2 * (radius / goldenRatio) * Real.sin (Real.pi / 5) *
        (goldenRatio * radius - (radius / goldenRatio) * Real.cos (Real.pi / 5)) := by
    simp only [p1StarTip, p1StarNotch, wheelRay, twiceSignedArea, cross, subtract,
      Real.cos_zero, Real.sin_zero, Real.cos_neg, Real.sin_neg, mul_one, mul_zero]
    ring
  rw [hid]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (div_pos hr hphi₀)) hsin) hpos

theorem p1_star_tip_turn_positive (center : Point) (radius rotation : ℝ)
    (hr : 0 < radius) :
    0 < twiceSignedArea (translatePoint center (p1StarNotch radius (-(Real.pi / 5) + rotation)))
      (translatePoint center (p1StarTip radius rotation))
      (translatePoint center (p1StarNotch radius (Real.pi / 5 + rotation))) := by
  rw [translate_preserves_signed_area]
  have h₀ : p1StarNotch radius (-(Real.pi / 5) + rotation) =
      rotatePoint rotation (p1StarNotch radius (-(Real.pi / 5))) :=
    wheel_ray_rotate (radius / goldenRatio) _ _
  have h₁ : p1StarTip radius rotation = rotatePoint rotation (p1StarTip radius 0) := by
    simpa [p1StarTip] using wheel_ray_rotate (goldenRatio * radius) 0 rotation
  have h₂ : p1StarNotch radius (Real.pi / 5 + rotation) =
      rotatePoint rotation (p1StarNotch radius (Real.pi / 5)) :=
    wheel_ray_rotate (radius / goldenRatio) _ _
  rw [h₀, h₁, h₂, rotate_preserves_signed_area]
  exact p1_star_tip_turn_positive_origin radius hr

noncomputable def p1StarTipAt (center : Point) (size rotation : ℝ) (k : Nat) : Point :=
  let radius := size / (2 * Real.sin (Real.pi / 5))
  translatePoint center (p1StarTip radius ((2 * (k : ℝ)) * (Real.pi / 5) + rotation))

noncomputable def p1StarNotchAt (center : Point) (size rotation : ℝ) (k : Nat) : Point :=
  let radius := size / (2 * Real.sin (Real.pi / 5))
  translatePoint center (p1StarNotch radius ((2 * (k : ℝ) + 1) * (Real.pi / 5) + rotation))

noncomputable def p1StarOutline (center : Point) (size rotation : ℝ) : List Point :=
  (List.range 5).flatMap
    (fun k => [p1StarTipAt center size rotation k, p1StarNotchAt center size rotation k])

theorem p1_star_outline_vertices (center : Point) (size rotation : ℝ) (k : Nat) (hk : k < 5) :
    (p1StarOutline center size rotation)[2 * k]? = some (p1StarTipAt center size rotation k) ∧
    (p1StarOutline center size rotation)[2 * k + 1]? =
      some (p1StarNotchAt center size rotation k) := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp [p1StarOutline, List.range, List.range.loop]

theorem p1_star_indexed_edge_squared (center : Point) (size rotation : ℝ) (k : Nat) :
    squaredDistance (p1StarTipAt center size rotation k) (p1StarNotchAt center size rotation k) =
      size ^ 2 := by
  have h := p1_star_edge_squared center size ((2 * (k : ℝ)) * (Real.pi / 5) + rotation)
  dsimp [p1StarTipAt, p1StarNotchAt] at ⊢
  dsimp only at h
  have heq : Real.pi / 5 + (2 * (k : ℝ) * (Real.pi / 5) + rotation) =
      (2 * (k : ℝ) + 1) * (Real.pi / 5) + rotation := by ring
  simpa only [heq] using h

theorem p1_star_indexed_next_edge_squared (center : Point) (size rotation : ℝ) (k : Nat) :
    squaredDistance (p1StarTipAt center size rotation (k + 1))
      (p1StarNotchAt center size rotation k) = size ^ 2 := by
  have h := p1_star_next_edge_squared center size ((2 * (k : ℝ)) * (Real.pi / 5) + rotation)
  dsimp [p1StarTipAt, p1StarNotchAt] at ⊢
  dsimp only at h
  have heq₁ : Real.pi / 5 + (2 * (k : ℝ) * (Real.pi / 5) + rotation) =
      (2 * (k : ℝ) + 1) * (Real.pi / 5) + rotation := by ring
  have heq₂ : 2 * (Real.pi / 5) + (2 * (k : ℝ) * (Real.pi / 5) + rotation) =
      2 * ((k + 1 : Nat) : ℝ) * (Real.pi / 5) + rotation := by push_cast; ring
  simpa only [heq₁, heq₂] using h

theorem p1_star_tip_periodic (center : Point) (size rotation : ℝ) (k : Nat) :
    p1StarTipAt center size rotation (k + 5) = p1StarTipAt center size rotation k := by
  have heq : 2 * ((k + 5 : Nat) : ℝ) * (Real.pi / 5) + rotation =
      (2 * (k : ℝ) * (Real.pi / 5) + rotation) + 2 * Real.pi := by push_cast; ring
  simp only [p1StarTipAt, heq, p1StarTip, wheelRay, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem p1_star_notch_periodic (center : Point) (size rotation : ℝ) (k : Nat) :
    p1StarNotchAt center size rotation (k + 5) = p1StarNotchAt center size rotation k := by
  have heq : (2 * ((k + 5 : Nat) : ℝ) + 1) * (Real.pi / 5) + rotation =
      ((2 * (k : ℝ) + 1) * (Real.pi / 5) + rotation) + 2 * Real.pi := by push_cast; ring
  simp only [p1StarNotchAt, heq, p1StarNotch, wheelRay,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem p1_star_indexed_wrapped_edge_squared
    (center : Point) (size rotation : ℝ) (k : Nat) (hk : k < 5) :
    squaredDistance (p1StarTipAt center size rotation ((k + 1) % 5))
      (p1StarNotchAt center size rotation k) = size ^ 2 := by
  by_cases h : k = 4
  · subst k
    have hp : p1StarTipAt center size rotation 5 = p1StarTipAt center size rotation 0 := by
      simpa using p1_star_tip_periodic center size rotation 0
    simpa [hp] using p1_star_indexed_next_edge_squared center size rotation 4
  · have hm : (k + 1) % 5 = k + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    exact p1_star_indexed_next_edge_squared center size rotation k

/-- Every consecutive pair in the modeled closed star outline has squared length `size ^ 2`. -/
theorem p1_star_outline_edges (center : Point) (size rotation : ℝ) (k : Nat) (hk : k < 5)
    (hsize : size ≠ 0) :
    ∃ a b c, (p1StarOutline center size rotation)[2 * k]? = some a ∧
      (p1StarOutline center size rotation)[2 * k + 1]? = some b ∧
      (p1StarOutline center size rotation)[(2 * k + 2) % 10]? = some c ∧
      a ≠ b ∧ b ≠ c ∧ squaredDistance a b = size ^ 2 ∧ squaredDistance b c = size ^ 2 := by
  have hi : (2 * k + 2) % 10 = 2 * ((k + 1) % 5) := by omega
  have hk' : (k + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
  have h1 := p1_star_indexed_edge_squared center size rotation k
  have h2 : squaredDistance (p1StarNotchAt center size rotation k)
      (p1StarTipAt center size rotation ((k + 1) % 5)) = size ^ 2 := by
    rw [squaredDistance_comm]
    exact p1_star_indexed_wrapped_edge_squared center size rotation k hk
  refine ⟨p1StarTipAt center size rotation k, p1StarNotchAt center size rotation k,
    p1StarTipAt center size rotation ((k + 1) % 5),
    (p1_star_outline_vertices center size rotation k hk).1,
    (p1_star_outline_vertices center size rotation k hk).2, ?_,
    ne_of_squaredDistance_ne_zero (h1.symm ▸ pow_ne_zero 2 hsize),
    ne_of_squaredDistance_ne_zero (h2.symm ▸ pow_ne_zero 2 hsize), h1, h2⟩
  rw [hi]
  exact (p1_star_outline_vertices center size rotation ((k + 1) % 5) hk').1

theorem p1_star_indexed_notch_turn (center : Point) (size rotation : ℝ) (k : Nat)
    (hs : 0 < size) :
    twiceSignedArea (p1StarTipAt center size rotation k) (p1StarNotchAt center size rotation k)
      (p1StarTipAt center size rotation (k + 1)) < 0 := by
  let radius := size / (2 * Real.sin (Real.pi / 5))
  let angle := 2 * (k : ℝ) * (Real.pi / 5) + rotation
  have hsin : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hr : 0 < radius := div_pos hs (mul_pos (by norm_num) hsin)
  have h := p1_star_notch_turn_negative center radius angle hr
  have heq₁ : Real.pi / 5 + angle = (2 * (k : ℝ) + 1) * (Real.pi / 5) + rotation := by
    dsimp [angle]; ring
  have heq₂ : 2 * (Real.pi / 5) + angle =
      2 * ((k + 1 : Nat) : ℝ) * (Real.pi / 5) + rotation := by
    dsimp [angle]; push_cast; ring
  change twiceSignedArea (translatePoint center (p1StarTip radius angle))
    (translatePoint center (p1StarNotch radius ((2 * (k : ℝ) + 1) * (Real.pi / 5) + rotation)))
    (translatePoint center (p1StarTip radius
      (2 * ((k + 1 : Nat) : ℝ) * (Real.pi / 5) + rotation))) < 0
  rw [← heq₁, ← heq₂]
  exact h

theorem p1_star_indexed_tip_turn (center : Point) (size rotation : ℝ) (k : Nat)
    (hs : 0 < size) :
    0 < twiceSignedArea (p1StarNotchAt center size rotation k)
      (p1StarTipAt center size rotation (k + 1))
      (p1StarNotchAt center size rotation (k + 1)) := by
  let radius := size / (2 * Real.sin (Real.pi / 5))
  let angle := 2 * ((k + 1 : Nat) : ℝ) * (Real.pi / 5) + rotation
  have hsin : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hr : 0 < radius := div_pos hs (mul_pos (by norm_num) hsin)
  have h := p1_star_tip_turn_positive center radius angle hr
  have heq₀ : -(Real.pi / 5) + angle = (2 * (k : ℝ) + 1) * (Real.pi / 5) + rotation := by
    dsimp [angle]; push_cast; ring
  have heq₂ : Real.pi / 5 + angle =
      (2 * ((k + 1 : Nat) : ℝ) + 1) * (Real.pi / 5) + rotation := by
    dsimp [angle]; ring
  change 0 < twiceSignedArea
    (translatePoint center (p1StarNotch radius
      ((2 * (k : ℝ) + 1) * (Real.pi / 5) + rotation)))
    (translatePoint center (p1StarTip radius angle))
    (translatePoint center (p1StarNotch radius
      ((2 * ((k + 1 : Nat) : ℝ) + 1) * (Real.pi / 5) + rotation)))
  rw [← heq₀, ← heq₂]
  exact h

/-- Every notch turns negatively and every tip positively, including at the closure. -/
theorem p1_star_outline_turns (center : Point) (size rotation : ℝ) (k : Nat)
    (hk : k < 5) (hs : 0 < size) :
    ∃ a b c d, (p1StarOutline center size rotation)[2 * k]? = some a ∧
      (p1StarOutline center size rotation)[2 * k + 1]? = some b ∧
      (p1StarOutline center size rotation)[(2 * k + 2) % 10]? = some c ∧
      (p1StarOutline center size rotation)[(2 * k + 3) % 10]? = some d ∧
      twiceSignedArea a b c < 0 ∧ 0 < twiceSignedArea b c d := by
  have hi : (2 * k + 2) % 10 = 2 * ((k + 1) % 5) := by omega
  have hj : (2 * k + 3) % 10 = 2 * ((k + 1) % 5) + 1 := by omega
  have hk' : (k + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hturn :
      twiceSignedArea (p1StarTipAt center size rotation k)
        (p1StarNotchAt center size rotation k)
        (p1StarTipAt center size rotation ((k + 1) % 5)) < 0 ∧
      0 < twiceSignedArea (p1StarNotchAt center size rotation k)
        (p1StarTipAt center size rotation ((k + 1) % 5))
        (p1StarNotchAt center size rotation ((k + 1) % 5)) := by
    by_cases h : k = 4
    · subst k
      have htip : p1StarTipAt center size rotation 5 = p1StarTipAt center size rotation 0 := by
        simpa using p1_star_tip_periodic center size rotation 0
      have hnotch :
          p1StarNotchAt center size rotation 5 = p1StarNotchAt center size rotation 0 := by
        simpa using p1_star_notch_periodic center size rotation 0
      constructor
      · simpa [htip] using p1_star_indexed_notch_turn center size rotation 4 hs
      · simpa [htip, hnotch] using p1_star_indexed_tip_turn center size rotation 4 hs
    · have hm : (k + 1) % 5 = k + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      exact ⟨p1_star_indexed_notch_turn center size rotation k hs,
        p1_star_indexed_tip_turn center size rotation k hs⟩
  refine ⟨p1StarTipAt center size rotation k, p1StarNotchAt center size rotation k,
    p1StarTipAt center size rotation ((k + 1) % 5),
    p1StarNotchAt center size rotation ((k + 1) % 5),
    (p1_star_outline_vertices center size rotation k hk).1,
    (p1_star_outline_vertices center size rotation k hk).2, ?_, ?_, hturn.1, hturn.2⟩
  · rw [hi]
    exact (p1_star_outline_vertices center size rotation ((k + 1) % 5) hk').1
  · rw [hj]
    exact (p1_star_outline_vertices center size rotation ((k + 1) % 5) hk').2

noncomputable def p1BoatOutline (center : Point) (size rotation : ℝ) : List Point :=
  let r := size / (2 * Real.sin (Real.pi / 5))
  [translatePoint center (p1StarTip r (-(2 * (Real.pi / 5)) + rotation)),
    translatePoint center (p1StarNotch r (-(Real.pi / 5) + rotation)),
    translatePoint center (p1StarTip r rotation),
    translatePoint center (p1StarNotch r (Real.pi / 5 + rotation)),
    translatePoint center (p1StarTip r (2 * (Real.pi / 5) + rotation)),
    translatePoint center (p1StarNotch r (3 * (Real.pi / 5) + rotation)),
    translatePoint center (p1StarNotch r (-(3 * (Real.pi / 5)) + rotation))]

theorem p1_boat_outline_star_vertices (center : Point) (size rotation : ℝ) :
    p1BoatOutline center size rotation =
      [p1StarTipAt center size rotation 4, p1StarNotchAt center size rotation 4,
        p1StarTipAt center size rotation 0, p1StarNotchAt center size rotation 0,
        p1StarTipAt center size rotation 1, p1StarNotchAt center size rotation 1,
        p1StarNotchAt center size rotation 3] := by
  have h1 : 8 * (Real.pi / 5) + rotation =
      (-(2 * (Real.pi / 5)) + rotation) + 2 * Real.pi := by ring
  have h2 : 9 * (Real.pi / 5) + rotation = (-(Real.pi / 5) + rotation) + 2 * Real.pi := by ring
  have h3 : 7 * (Real.pi / 5) + rotation =
      (-(3 * (Real.pi / 5)) + rotation) + 2 * Real.pi := by ring
  simp only [p1BoatOutline, p1StarTipAt, p1StarNotchAt, Nat.cast_ofNat]
  norm_num only
  rw [h1, h2, h3]
  simp [p1StarTip, p1StarNotch, wheelRay, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem p1_boat_base_edge_factor :
    (1 / goldenRatio) ^ 2 * 2 * (1 + Real.cos (Real.pi / 5)) =
      4 * (Real.sin (Real.pi / 5)) ^ 2 := by
  obtain ⟨_, _, hphi2, hinv⟩ := golden_ratio_properties
  have hcos : Real.cos (Real.pi / 5) = goldenRatio / 2 := by
    rw [Real.cos_pi_div_five]
    unfold goldenRatio
    ring
  have htrig := Real.sin_sq_add_cos_sq (Real.pi / 5)
  rw [hinv, hcos]
  rw [hcos] at htrig
  have hp3 : goldenRatio ^ 3 = 2 * goldenRatio + 1 := by
    nlinarith [hphi2, congrArg (fun x : ℝ => goldenRatio * x) hphi2]
  nlinarith [hphi2, htrig, hp3]

theorem p1_boat_base_edge_squared (center : Point) (size rotation : ℝ) :
    squaredDistance (p1StarNotchAt center size rotation 1)
      (p1StarNotchAt center size rotation 3) = size ^ 2 := by
  dsimp [p1StarNotchAt, p1StarNotch]
  rw [translate_preserves_squared_distance, wheel_ray_chord_squared]
  norm_num only [Nat.cast_ofNat]
  have he : 3 * (Real.pi / 5) + rotation - (7 * (Real.pi / 5) + rotation) =
      Real.pi / 5 - Real.pi := by ring
  rw [he, Real.cos_sub_pi]
  have hp : goldenRatio ≠ 0 := ne_of_gt (lt_trans zero_lt_one golden_ratio_properties.1)
  have hs := sin_pi_div_five_ne_zero
  have hf := p1_boat_base_edge_factor
  field_simp [hp] at hf
  have hx := congrArg (fun x : ℝ => size ^ 2 * x) hf
  field_simp [hp, hs]
  nlinarith [hx]

theorem p1_boat_outline_edges (center : Point) (size rotation : ℝ) (k : ℕ) (hk : k < 7)
    (hsize : size ≠ 0) :
    ∃ a b, (p1BoatOutline center size rotation)[k]? = some a ∧
      (p1BoatOutline center size rotation)[(k + 1) % 7]? = some b ∧
      a ≠ b ∧ squaredDistance a b = size ^ 2 := by
  have mk {a b : Point} (h : squaredDistance a b = size ^ 2) :
      a ≠ b ∧ squaredDistance a b = size ^ 2 :=
    ⟨ne_of_squaredDistance_ne_zero (h.symm ▸ pow_ne_zero 2 hsize), h⟩
  rw [p1_boat_outline_star_vertices]
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Nat.reduceAdd, Nat.reduceMod, Option.some.injEq] <;>
    refine ⟨_, _, rfl, rfl, mk ?_⟩
  · exact p1_star_indexed_edge_squared center size rotation 4
  · rw [squaredDistance_comm]
    have he : p1StarTipAt center size rotation 5 = p1StarTipAt center size rotation 0 := by
      simpa using p1_star_tip_periodic center size rotation 0
    simpa [he] using p1_star_indexed_next_edge_squared center size rotation 4
  · exact p1_star_indexed_edge_squared center size rotation 0
  · rw [squaredDistance_comm]
    exact p1_star_indexed_next_edge_squared center size rotation 0
  · exact p1_star_indexed_edge_squared center size rotation 1
  · exact p1_boat_base_edge_squared center size rotation
  · rw [squaredDistance_comm]
    exact p1_star_indexed_next_edge_squared center size rotation 3

end TessellaProofs
