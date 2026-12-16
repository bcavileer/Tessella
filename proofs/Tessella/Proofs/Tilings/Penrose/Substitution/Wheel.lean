module

public import Tessella.Proofs.Tilings.Penrose.Substitution.Coverage
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic


/-!
# Tessella.Proofs.Tilings.Penrose.Substitution.Wheel

* **Assurance tier:** Exact model (Mathlib proof).
* **Proof boundary:** Proves properties of the exact mathematical model under standard axioms; does not verify host {name}`Float` pruning or rendering.
-/

@[expose] public section

namespace Tessella.Proofs

noncomputable def wheelRay (radius angle : ℝ) : ℂ :=
  ⟨radius * Real.cos angle, radius * Real.sin angle⟩

def wheelOrigin : ℂ := ⟨0, 0⟩

noncomputable def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def inverseGoldenRatio : ℝ := 1 / goldenRatio

theorem golden_ratio_properties : 1 < goldenRatio ∧ goldenRatio < 3 ∧
    goldenRatio ^ 2 = goldenRatio + 1 ∧ 1 / goldenRatio = goldenRatio - 1 := by
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h₁ : 1 < goldenRatio := by unfold goldenRatio; nlinarith
  have h₃ : goldenRatio < 3 := by unfold goldenRatio; nlinarith
  have hsq : goldenRatio ^ 2 = goldenRatio + 1 := by unfold goldenRatio; nlinarith
  have hnz : goldenRatio ≠ 0 := ne_of_gt (lt_trans zero_lt_one h₁)
  refine ⟨h₁, h₃, hsq, ?_⟩
  field_simp
  nlinarith [hsq]

noncomputable def p3WheelTriangle (radius rotation : ℝ) (i : ℕ) : Triangle :=
  let b := wheelRay radius (((2 * (i : ℝ) - 1) * Real.pi) / 10 + rotation)
  let c := wheelRay radius (((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation)
  if i % 2 = 0 then ⟨false, wheelOrigin, c, b⟩ else ⟨false, wheelOrigin, b, c⟩

noncomputable def p2WheelTriangle (radius rotation : ℝ) (i : ℕ)
    (positive : Bool) : Triangle :=
  let axis := (2 * Real.pi * (i : ℝ)) / 5 + rotation
  let angle := axis + (if positive then Real.pi / 5 else -(Real.pi / 5))
  ⟨false, wheelRay radius axis, wheelOrigin, wheelRay radius angle⟩

theorem wheel_ray_determinant (radius a b : ℝ) :
    triangleDeterminant wheelOrigin (wheelRay radius a) (wheelRay radius b) =
      radius * radius * Real.sin (b - a) := by
  rw [Real.sin_sub]
  simp [triangleDeterminant, wheelOrigin, wheelRay]
  ring

theorem wheel_ray_chord_squared (radius a b : ℝ) :
    squaredDistance (wheelRay radius a) (wheelRay radius b) =
      2 * radius ^ 2 * (1 - Real.cos (a - b)) := by
  simp only [squaredDistance_eq, wheelRay, Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

theorem p3_wheel_rays_nondegenerate (radius a b : ℝ) (hr : radius ≠ 0)
    (hs : Real.sin (b - a) ≠ 0) :
    TriangleNondegenerate ⟨false, wheelOrigin, wheelRay radius a, wheelRay radius b⟩ := by
  change triangleDeterminant wheelOrigin (wheelRay radius a) (wheelRay radius b) ≠ 0
  rw [wheel_ray_determinant]
  exact mul_ne_zero (mul_ne_zero hr hr) hs

theorem p2_wheel_rays_nondegenerate (radius a b : ℝ) (hr : radius ≠ 0)
    (hs : Real.sin (b - a) ≠ 0) :
    TriangleNondegenerate ⟨false, wheelRay radius a, wheelOrigin, wheelRay radius b⟩ := by
  change triangleDeterminant (wheelRay radius a) wheelOrigin (wheelRay radius b) ≠ 0
  have hid : triangleDeterminant (wheelRay radius a) wheelOrigin (wheelRay radius b) =
      -(radius * radius * Real.sin (b - a)) := by
    rw [Real.sin_sub]
    simp [triangleDeterminant, wheelOrigin, wheelRay]
    ring
  rw [hid]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr hr) hs)

theorem sin_pi_div_five_ne_zero : Real.sin (Real.pi / 5) ≠ 0 := by
  apply ne_of_gt
  apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]

theorem wheel_inradius_factor_exceeds_nine_tenths :
    (9 : ℝ) / 10 < Real.cos (Real.pi / 10) := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos (Real.pi / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs2 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs3 : 2 < Real.sqrt 5 := by nlinarith
  have htwo := Real.cos_two_mul (Real.pi / 10)
  have he : 2 * (Real.pi / 10) = Real.pi / 5 := by ring
  rw [he, Real.cos_pi_div_five] at htwo
  by_contra hn
  have hn' : Real.cos (Real.pi / 10) ≤ 9 / 10 := le_of_not_gt hn
  have hx := mul_nonneg (sub_nonneg.mpr hn')
    (add_nonneg (le_of_lt hc) (by norm_num : (0 : ℝ) ≤ 9 / 10))
  nlinarith

theorem wheel_sector_sine_sum_le (angle theta : ℝ) :
    Real.sin (angle + Real.pi / 5 - theta) + Real.sin (theta - angle) ≤
      2 * Real.sin (Real.pi / 10) := by
  rw [Real.sin_add_sin]
  have he : (angle + Real.pi / 5 - theta + (theta - angle)) / 2 = Real.pi / 10 := by ring
  rw [he]
  have hs : 0 ≤ 2 * Real.sin (Real.pi / 10) := by
    have hp : 0 < Real.pi := Real.pi_pos
    have hsin := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 10) (by linarith) (by linarith)
    linarith
  have h := mul_le_mul_of_nonneg_left
    (Real.cos_le_one ((angle + Real.pi / 5 - theta - (theta - angle)) / 2)) hs
  nlinarith

theorem wheel_sector_weight_bound (radius distance angle theta : ℝ) (hr : 0 < radius)
    (hd : 0 ≤ distance) (hbound : distance ≤ (9 / 10 : ℝ) * radius) :
    distance * (Real.sin (angle + Real.pi / 5 - theta) + Real.sin (theta - angle)) ≤
      radius * Real.sin (Real.pi / 5) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (Real.pi / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : (9 : ℝ) / 10 < Real.cos (Real.pi / 10) :=
    wheel_inradius_factor_exceeds_nine_tenths
  have hfactor := mul_le_mul_of_nonneg_left (wheel_sector_sine_sum_le angle theta) hd
  have hsbound := mul_le_mul_of_nonneg_right hbound (le_of_lt hs)
  have hccomp := mul_le_mul_of_nonneg_left (le_of_lt hc) (le_of_lt hr)
  have hccomp' := mul_le_mul_of_nonneg_right hccomp (le_of_lt hs)
  have htwo := Real.sin_two_mul (Real.pi / 10)
  have he : 2 * (Real.pi / 10) = Real.pi / 5 := by ring
  rw [he] at htwo
  nlinarith

theorem wheel_cos_interpolation (a b theta : ℝ) :
    Real.cos theta * Real.sin (b - a) =
      Real.sin (b - theta) * Real.cos a + Real.sin (theta - a) * Real.cos b := by
  rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
  have h := Real.sin_sq_add_cos_sq a
  nlinarith [h]

theorem wheel_sin_interpolation (a b theta : ℝ) :
    Real.sin theta * Real.sin (b - a) =
      Real.sin (b - theta) * Real.sin a + Real.sin (theta - a) * Real.sin b := by
  rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
  have h := Real.sin_sq_add_cos_sq a
  nlinarith [h]

theorem wheel_sector_covers_radius (radius distance angle theta : ℝ) (hr : 0 < radius)
    (hd : 0 ≤ distance) (hbound : distance ≤ (9 / 10 : ℝ) * radius)
    (ha : angle ≤ theta) (hb : theta ≤ angle + Real.pi / 5) :
    InTriangle (wheelRay distance theta) wheelOrigin (wheelRay radius angle)
      (wheelRay radius (angle + Real.pi / 5)) := by
  let s := Real.sin (Real.pi / 5)
  let A := Real.sin (angle + Real.pi / 5 - theta)
  let B := Real.sin (theta - angle)
  have hpi := Real.pi_pos
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin : 0 < Real.sin (Real.pi / 5) := hs
  have hA0 : 0 ≤ angle + Real.pi / 5 - theta := by linarith
  have hA1 : angle + Real.pi / 5 - theta ≤ Real.pi := by linarith
  have hB0 : 0 ≤ theta - angle := by linarith
  have hB1 : theta - angle ≤ Real.pi := by linarith
  have hA : 0 ≤ A := Real.sin_nonneg_of_nonneg_of_le_pi hA0 hA1
  have hB : 0 ≤ B := Real.sin_nonneg_of_nonneg_of_le_pi hB0 hB1
  have hden : 0 < radius * s := mul_pos hr hs
  have hw : distance * (A + B) ≤ radius * s :=
    wheel_sector_weight_bound radius distance angle theta hr hd hbound
  let v := distance * A / (radius * s)
  let w := distance * B / (radius * s)
  have hv : 0 ≤ v := div_nonneg (mul_nonneg hd hA) (le_of_lt hden)
  have hw' : 0 ≤ w := div_nonneg (mul_nonneg hd hB) (le_of_lt hden)
  have hvw : v + w ≤ 1 := by
    dsimp [v, w]
    rw [← add_div]
    apply (div_le_iff₀ hden).2
    nlinarith
  refine ⟨1 - v - w, v, w, by linarith, hv, hw', by ring, Complex.ext ?_ ?_⟩
  · simp only [wheelRay, wheelOrigin, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have he : angle + Real.pi / 5 - angle = Real.pi / 5 := by ring
    have hc := wheel_cos_interpolation angle (angle + Real.pi / 5) theta
    rw [he] at hc
    have hscale := congrArg (fun x : ℝ => distance * x) hc
    dsimp [v, w, A, B, s]
    field_simp [ne_of_gt hr, ne_of_gt hsin]
    have ea : (angle * 5 + Real.pi - 5 * theta) / 5 = angle + Real.pi / 5 - theta := by ring
    have eb : (angle * 5 + Real.pi) / 5 = angle + Real.pi / 5 := by ring
    rw [ea, eb]
    nlinarith [hscale]
  · simp only [wheelRay, wheelOrigin, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have he : angle + Real.pi / 5 - angle = Real.pi / 5 := by ring
    have hc := wheel_sin_interpolation angle (angle + Real.pi / 5) theta
    rw [he] at hc
    have hscale := congrArg (fun x : ℝ => distance * x) hc
    dsimp [v, w, A, B, s]
    field_simp [ne_of_gt hr, ne_of_gt hsin]
    have ea : (angle * 5 + Real.pi - 5 * theta) / 5 = angle + Real.pi / 5 - theta := by ring
    have eb : (angle * 5 + Real.pi) / 5 = angle + Real.pi / 5 := by ring
    rw [ea, eb]
    nlinarith [hscale]

theorem inverse_golden_ratio_range : 0 < inverseGoldenRatio ∧ inverseGoldenRatio < 1 := by
  have hphi : 1 < goldenRatio := golden_ratio_properties.1
  constructor
  · unfold inverseGoldenRatio
    exact div_pos zero_lt_one (lt_trans zero_lt_one hphi)
  · unfold inverseGoldenRatio
    exact (div_lt_one (lt_trans zero_lt_one hphi)).2 hphi

theorem p3_wheel_nondegenerate (radius rotation : ℝ) (i : ℕ) (hr : radius ≠ 0) :
    TriangleNondegenerate (p3WheelTriangle radius rotation i) := by
  have hs : Real.sin ((((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation) -
      (((2 * (i : ℝ) - 1) * Real.pi) / 10 + rotation)) ≠ 0 := by
    convert sin_pi_div_five_ne_zero using 1; congr 1; ring
  unfold p3WheelTriangle
  dsimp only
  split
  · change triangleDeterminant wheelOrigin _ _ ≠ 0
    rw [triangle_determinant_swap, wheel_ray_determinant]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr hr) hs)
  · exact p3_wheel_rays_nondegenerate radius _ _ hr hs

theorem p2_wheel_nondegenerate (radius rotation : ℝ) (i : ℕ) (positive : Bool)
    (hr : radius ≠ 0) : TriangleNondegenerate (p2WheelTriangle radius rotation i positive) := by
  unfold p2WheelTriangle
  dsimp only
  apply p2_wheel_rays_nondegenerate radius _ _ hr
  cases positive <;> simp only [Bool.false_eq_true, reduceIte]
  · have hs : Real.sin (-(Real.pi / 5)) ≠ 0 := by
      simpa using neg_ne_zero.mpr sin_pi_div_five_ne_zero
    convert hs using 1; congr 1; ring
  · convert sin_pi_div_five_ne_zero using 1; congr 1; ring

theorem p2_wheel_same_axis_disjoint (radius rotation : ℝ) (i : ℕ) (hr : radius ≠ 0) :
    ∀ p, InTriangleInterior p (p2WheelTriangle radius rotation i true).a
      (p2WheelTriangle radius rotation i true).b (p2WheelTriangle radius rotation i true).c →
    InTriangleInterior p (p2WheelTriangle radius rotation i false).a
      (p2WheelTriangle radius rotation i false).b (p2WheelTriangle radius rotation i false).c →
    False := by
  let axis := (2 * Real.pi * (i : ℝ)) / 5 + rotation
  let a := wheelRay radius axis
  let cplus := wheelRay radius (axis + Real.pi / 5)
  let cminus := wheelRay radius (axis - Real.pi / 5)
  have hs : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hrad : 0 < radius * radius := mul_self_pos.mpr hr
  have determinant (x : ℂ) :
      triangleDeterminant x wheelOrigin a = -triangleDeterminant wheelOrigin x a := by
    simp [triangleDeterminant]; ring
  have hp : 0 < triangleDeterminant cplus wheelOrigin a := by
    rw [determinant]
    dsimp [cplus, a]
    rw [wheel_ray_determinant]
    have heq : axis - (axis + Real.pi / 5) = -(Real.pi / 5) := by ring
    rw [heq, Real.sin_neg]
    have h := mul_pos hrad hs
    nlinarith
  have hm : triangleDeterminant cminus wheelOrigin a < 0 := by
    rw [determinant]
    dsimp [cminus, a]
    rw [wheel_ray_determinant]
    have heq : axis - (axis - Real.pi / 5) = Real.pi / 5 := by ring
    rw [heq]
    have h := mul_pos hrad hs
    linarith
  intro p hleft hright
  apply shared_seam_opposite_sides_disjoint cplus cminus wheelOrigin a hp hm p
  · change InTriangleInterior p a wheelOrigin cplus at hleft
    exact interior_rotate (interior_swap hleft)
  · change InTriangleInterior p a wheelOrigin cminus at hright
    exact interior_rotate (interior_swap hright)

theorem adjacent_wheel_sectors_disjoint (radius angle : ℝ) (hr : radius ≠ 0) :
    ∀ p, InTriangleInterior p wheelOrigin (wheelRay radius angle)
        (wheelRay radius (angle + Real.pi / 5)) →
      InTriangleInterior p wheelOrigin (wheelRay radius (angle + Real.pi / 5))
        (wheelRay radius (angle + 2 * (Real.pi / 5))) → False := by
  let a := wheelRay radius angle
  let b := wheelRay radius (angle + Real.pi / 5)
  let c := wheelRay radius (angle + 2 * (Real.pi / 5))
  have hs : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hrad : 0 < radius * radius := mul_self_pos.mpr hr
  have determinant (x : ℂ) :
      triangleDeterminant x wheelOrigin b = -triangleDeterminant wheelOrigin x b := by
    simp [triangleDeterminant]; ring
  have hpos : 0 < triangleDeterminant c wheelOrigin b := by
    rw [determinant]
    dsimp [c, b]
    rw [wheel_ray_determinant]
    have heq : angle + Real.pi / 5 - (angle + 2 * (Real.pi / 5)) =
        -(Real.pi / 5) := by ring
    rw [heq, Real.sin_neg]
    have h := mul_pos hrad hs
    nlinarith
  have hneg : triangleDeterminant a wheelOrigin b < 0 := by
    rw [determinant]
    dsimp [a, b]
    rw [wheel_ray_determinant]
    have heq : angle + Real.pi / 5 - angle = Real.pi / 5 := by ring
    rw [heq]
    have h := mul_pos hrad hs
    linarith
  intro p hleft hright
  apply shared_seam_opposite_sides_disjoint c a wheelOrigin b hpos hneg p
  · change InTriangleInterior p wheelOrigin b c at hright
    exact interior_rotate (interior_rotate hright)
  · change InTriangleInterior p wheelOrigin a b at hleft
    exact interior_swap (interior_rotate hleft)

theorem p3_wheel_interior_canonical (radius rotation : ℝ) (i : Nat) (p : ℂ)
    (h : InTriangleInterior p (p3WheelTriangle radius rotation i).a
      (p3WheelTriangle radius rotation i).b (p3WheelTriangle radius rotation i).c) :
    InTriangleInterior p wheelOrigin
      (wheelRay radius (((2 * (i : ℝ) - 1) * Real.pi) / 10 + rotation))
      (wheelRay radius (((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation)) := by
  unfold p3WheelTriangle at h
  dsimp only at h
  split at h
  · exact interior_swap h
  · exact h

theorem wheel_angle_sector (base theta : ℝ) :
    ∃ (i : ℕ) (turns : ℤ), i < 10 ∧
      base + i * (Real.pi / 5) ≤ theta - turns * (2 * Real.pi) ∧
      theta - turns * (2 * Real.pi) ≤ base + (i + 1) * (Real.pi / 5) := by
  let width : ℝ := Real.pi / 5
  let circle : ℝ := 2 * Real.pi
  have hw : 0 < width := by dsimp [width]; linarith [Real.pi_pos]
  have hc : 0 < circle := by dsimp [circle]; linarith [Real.pi_pos]
  have he : circle = 10 * width := by dsimp [circle, width]; ring
  let q := (theta - base) / circle
  let turns := ⌊q⌋
  have hf : (turns : ℝ) ≤ q := Int.floor_le q
  have hg : q < (turns : ℝ) + 1 := Int.lt_floor_add_one q
  have hf' := (le_div_iff₀ hc).mp hf
  have hg' := (div_lt_iff₀ hc).mp hg
  let t := theta - (turns : ℝ) * circle
  have ht0 : 0 ≤ t - base := by dsimp [t]; nlinarith
  have ht1 : t - base < circle := by dsimp [t]; nlinarith
  let v := (t - base) / width
  have hv0 : 0 ≤ v := div_nonneg ht0 (le_of_lt hw)
  have hv10 : v < 10 := by
    dsimp [v]
    apply (div_lt_iff₀ hw).2
    rw [← he]
    exact ht1
  let i := ⌊v⌋₊
  have hi : i < 10 := (Nat.floor_lt hv0).2 (by simpa using hv10)
  have hilow : (i : ℝ) ≤ v := Nat.floor_le hv0
  have hihigh : v < (i : ℝ) + 1 := Nat.lt_floor_add_one v
  have hlow := (le_div_iff₀ hw).mp hilow
  have hhigh := (div_lt_iff₀ hw).mp hihigh
  refine ⟨i, turns, hi, ?_, ?_⟩
  · change base + (i : ℝ) * width ≤ t
    linarith
  · change t ≤ base + ((i : ℝ) + 1) * width
    linarith

theorem p3_wheel_sector_covers_radius (radius distance rotation theta : ℝ) (i : ℕ)
    (hr : 0 < radius) (hd : 0 ≤ distance)
    (hbound : distance ≤ (9 / 10 : ℝ) * radius)
    (ha : ((2 * (i : ℝ) - 1) * Real.pi) / 10 + rotation ≤ theta)
    (hb : theta ≤ ((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation) :
    InTriangle (wheelRay distance theta) (p3WheelTriangle radius rotation i).a
      (p3WheelTriangle radius rotation i).b (p3WheelTriangle radius rotation i).c := by
  let angle := ((2 * (i : ℝ) - 1) * Real.pi) / 10 + rotation
  have he : ((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation = angle + Real.pi / 5 := by
    dsimp [angle]; ring
  have h := wheel_sector_covers_radius radius distance angle theta hr hd hbound ha
    (by rw [← he]; exact hb)
  unfold p3WheelTriangle
  dsimp only
  rw [he]
  split
  · exact triangle_swap h
  · exact h

theorem p3_wheel_covers_polar (radius distance rotation theta : ℝ) (hr : 0 < radius)
    (hd : 0 ≤ distance) (hbound : distance ≤ (9 / 10 : ℝ) * radius) :
    ∃ i : ℕ, i < 10 ∧ InTriangle (wheelRay distance theta)
      (p3WheelTriangle radius rotation i).a (p3WheelTriangle radius rotation i).b
      (p3WheelTriangle radius rotation i).c := by
  obtain ⟨i, turns, hi, hlo, hhi⟩ := wheel_angle_sector (rotation - Real.pi / 10) theta
  let theta' := theta - (turns : ℝ) * (2 * Real.pi)
  have hstart : (rotation - Real.pi / 10) + (i : ℝ) * (Real.pi / 5) =
      ((2 * (i : ℝ) - 1) * Real.pi) / 10 + rotation := by ring
  have hend : (rotation - Real.pi / 10) + ((i : ℝ) + 1) * (Real.pi / 5) =
      ((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation := by ring
  have hlo' : ((2 * (i : ℝ) - 1) * Real.pi) / 10 + rotation ≤ theta' := by
    change (rotation - Real.pi / 10) + (i : ℝ) * (Real.pi / 5) ≤ theta' at hlo
    rwa [hstart] at hlo
  have hhi' : theta' ≤ ((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation := by
    change theta' ≤ (rotation - Real.pi / 10) + ((i : ℝ) + 1) * (Real.pi / 5) at hhi
    rwa [hend] at hhi
  have heq : wheelRay distance theta = wheelRay distance theta' := by
    have ht : theta = theta' + (turns : ℝ) * (2 * Real.pi) := by dsimp [theta']; ring
    nth_rw 1 [ht]
    simp [wheelRay, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  refine ⟨i, hi, ?_⟩
  rw [heq]
  exact p3_wheel_sector_covers_radius radius distance rotation theta' i hr hd hbound hlo' hhi'

theorem p3_wheel_triangle_canonical (radius rotation : ℝ) (i : ℕ) (p : ℂ)
    (h : InTriangle p (p3WheelTriangle radius rotation i).a
      (p3WheelTriangle radius rotation i).b (p3WheelTriangle radius rotation i).c) :
    InTriangle p wheelOrigin
      (wheelRay radius (((2 * (i : ℝ) - 1) * Real.pi) / 10 + rotation))
      (wheelRay radius (((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation)) := by
  unfold p3WheelTriangle at h
  dsimp only at h
  split at h
  · exact triangle_swap h
  · exact h

theorem p3_even_sector_in_p2 (radius rotation : ℝ) (i : ℕ) (p : ℂ)
    (h : InTriangle p (p3WheelTriangle radius (rotation - Real.pi / 10) (2 * i)).a
      (p3WheelTriangle radius (rotation - Real.pi / 10) (2 * i)).b
      (p3WheelTriangle radius (rotation - Real.pi / 10) (2 * i)).c) :
    InTriangle p (p2WheelTriangle radius rotation i false).a
      (p2WheelTriangle radius rotation i false).b (p2WheelTriangle radius rotation i false).c := by
  have hc := p3_wheel_triangle_canonical radius (rotation - Real.pi / 10) (2 * i) p h
  have hlo : ((2 * ((2 * i : ℕ) : ℝ) - 1) * Real.pi) / 10 + (rotation - Real.pi / 10) =
      (2 * Real.pi * (i : ℝ)) / 5 + rotation + -(Real.pi / 5) := by push_cast; ring
  have hhi : ((2 * ((2 * i : ℕ) : ℝ) + 1) * Real.pi) / 10 + (rotation - Real.pi / 10) =
      (2 * Real.pi * (i : ℝ)) / 5 + rotation := by push_cast; ring
  rw [hlo, hhi] at hc
  change InTriangle p (wheelRay radius ((2 * Real.pi * (i : ℝ)) / 5 + rotation)) wheelOrigin
    (wheelRay radius ((2 * Real.pi * (i : ℝ)) / 5 + rotation + -(Real.pi / 5)))
  exact triangle_rotate (triangle_rotate hc)

theorem p3_odd_sector_in_p2 (radius rotation : ℝ) (i : ℕ) (p : ℂ)
    (h : InTriangle p (p3WheelTriangle radius (rotation - Real.pi / 10) (2 * i + 1)).a
      (p3WheelTriangle radius (rotation - Real.pi / 10) (2 * i + 1)).b
      (p3WheelTriangle radius (rotation - Real.pi / 10) (2 * i + 1)).c) :
    InTriangle p (p2WheelTriangle radius rotation i true).a
      (p2WheelTriangle radius rotation i true).b (p2WheelTriangle radius rotation i true).c := by
  have hc := p3_wheel_triangle_canonical radius (rotation - Real.pi / 10) (2 * i + 1) p h
  have hlo : ((2 * ((2 * i + 1 : ℕ) : ℝ) - 1) * Real.pi) / 10 +
      (rotation - Real.pi / 10) = (2 * Real.pi * (i : ℝ)) / 5 + rotation := by push_cast; ring
  have hhi : ((2 * ((2 * i + 1 : ℕ) : ℝ) + 1) * Real.pi) / 10 +
      (rotation - Real.pi / 10) =
      (2 * Real.pi * (i : ℝ)) / 5 + rotation + Real.pi / 5 := by push_cast; ring
  rw [hlo, hhi] at hc
  change InTriangle p (wheelRay radius ((2 * Real.pi * (i : ℝ)) / 5 + rotation)) wheelOrigin
    (wheelRay radius ((2 * Real.pi * (i : ℝ)) / 5 + rotation + Real.pi / 5))
  exact triangle_swap (triangle_rotate hc)

theorem p2_wheel_covers_polar (radius distance rotation theta : ℝ) (hr : 0 < radius)
    (hd : 0 ≤ distance) (hbound : distance ≤ (9 / 10 : ℝ) * radius) :
    ∃ (i : ℕ) (positive : Bool), i < 5 ∧ InTriangle (wheelRay distance theta)
      (p2WheelTriangle radius rotation i positive).a (p2WheelTriangle radius rotation i positive).b
      (p2WheelTriangle radius rotation i positive).c := by
  obtain ⟨j, hj, hjmem⟩ :=
    p3_wheel_covers_polar radius distance (rotation - Real.pi / 10) theta hr hd hbound
  let i := j / 2
  have hi : i < 5 := by dsimp [i]; omega
  by_cases he : j % 2 = 0
  · have eq : j = 2 * i := by dsimp [i]; omega
    rw [eq] at hjmem
    exact ⟨i, false, hi, p3_even_sector_in_p2 radius rotation i _ hjmem⟩
  · have eq : j = 2 * i + 1 := by dsimp [i]; omega
    rw [eq] at hjmem
    exact ⟨i, true, hi, p3_odd_sector_in_p2 radius rotation i _ hjmem⟩

theorem interior_line_determinant (p origin line a b : ℂ)
    (h : InTriangleInterior p origin a b) :
    ∃ v w : ℝ, 0 < v ∧ 0 < w ∧ triangleDeterminant origin line p =
      v * triangleDeterminant origin line a + w * triangleDeterminant origin line b := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
  refine ⟨v, w, hv, hw, ?_⟩
  have he : u = 1 - v - w := by linarith
  simp only [triangleDeterminant, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero, he]
  ring

theorem opposite_halfplanes_interiors_disjoint (origin line a b c d : ℂ)
    (ha : triangleDeterminant origin line a < 0)
    (hb : triangleDeterminant origin line b ≤ 0)
    (hc : 0 ≤ triangleDeterminant origin line c)
    (hd : 0 ≤ triangleDeterminant origin line d) :
    ∀ p, InTriangleInterior p origin a b → InTriangleInterior p origin c d → False := by
  intro p h₁ h₂
  obtain ⟨v, w, hv, hw, he⟩ := interior_line_determinant p origin line a b h₁
  obtain ⟨x, y, hx, hy, he'⟩ := interior_line_determinant p origin line c d h₂
  have hvdet := mul_neg_of_pos_of_neg hv ha
  have hwdet := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hw) hb
  have hxdet := mul_nonneg (le_of_lt hx) hc
  have hydet := mul_nonneg (le_of_lt hy) hd
  linarith

theorem separated_wheel_sectors_disjoint (radius angle distance : ℝ) (hr : radius ≠ 0)
    (hlo : 1 ≤ distance) (hhi : distance ≤ 5) :
    ∀ p, InTriangleInterior p wheelOrigin (wheelRay radius angle)
      (wheelRay radius (angle + Real.pi / 5)) →
      InTriangleInterior p wheelOrigin (wheelRay radius (angle + distance * (Real.pi / 5)))
      (wheelRay radius (angle + (distance + 1) * (Real.pi / 5))) → False := by
  let line := wheelRay radius (angle + Real.pi / 5)
  have hrad : 0 < radius * radius := mul_self_pos.mpr hr
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlo' : 0 ≤ (distance - 1) * (Real.pi / 5) := by nlinarith
  have hhi' : (distance - 1) * (Real.pi / 5) ≤ Real.pi := by nlinarith
  have hlo'' : 0 ≤ distance * (Real.pi / 5) := by nlinarith
  have hhi'' : distance * (Real.pi / 5) ≤ Real.pi := by nlinarith
  apply opposite_halfplanes_interiors_disjoint wheelOrigin line (wheelRay radius angle) line
    (wheelRay radius (angle + distance * (Real.pi / 5)))
    (wheelRay radius (angle + (distance + 1) * (Real.pi / 5)))
  · dsimp [line]
    rw [wheel_ray_determinant]
    have he : angle - (angle + Real.pi / 5) = -(Real.pi / 5) := by ring
    rw [he, Real.sin_neg]
    have hs : 0 < Real.sin (Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h := mul_pos hrad hs
    nlinarith
  · dsimp [line]
    rw [wheel_ray_determinant]
    simp
  · dsimp [line]
    rw [wheel_ray_determinant]
    have he : angle + distance * (Real.pi / 5) - (angle + Real.pi / 5) =
        (distance - 1) * (Real.pi / 5) := by ring
    rw [he]
    exact mul_nonneg (le_of_lt hrad) (Real.sin_nonneg_of_nonneg_of_le_pi hlo' hhi')
  · dsimp [line]
    rw [wheel_ray_determinant]
    have he : angle + (distance + 1) * (Real.pi / 5) - (angle + Real.pi / 5) =
        distance * (Real.pi / 5) := by ring
    rw [he]
    exact mul_nonneg (le_of_lt hrad) (Real.sin_nonneg_of_nonneg_of_le_pi hlo'' hhi'')

theorem p3_wheel_separated_disjoint (radius rotation : ℝ) (i j : ℕ) (hr : radius ≠ 0)
    (hij : i < j) (hbound : j ≤ i + 5) :
    ∀ p, InTriangleInterior p (p3WheelTriangle radius rotation i).a
      (p3WheelTriangle radius rotation i).b (p3WheelTriangle radius rotation i).c →
    InTriangleInterior p (p3WheelTriangle radius rotation j).a
      (p3WheelTriangle radius rotation j).b (p3WheelTriangle radius rotation j).c → False := by
  let angle := ((2 * (i : ℝ) - 1) * Real.pi) / 10 + rotation
  let distance := (j : ℝ) - (i : ℝ)
  have hlo : 1 ≤ distance := by
    dsimp [distance]
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith
  have hhi : distance ≤ 5 := by
    dsimp [distance]
    have h : (j : ℝ) ≤ i + 5 := by exact_mod_cast hbound
    linarith
  have hmid : ((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation =
      angle + Real.pi / 5 := by dsimp [angle]; ring
  have hstart : ((2 * (j : ℝ) - 1) * Real.pi) / 10 + rotation =
      angle + distance * (Real.pi / 5) := by dsimp [angle, distance]; ring
  have hnext : ((2 * (j : ℝ) + 1) * Real.pi) / 10 + rotation =
      angle + (distance + 1) * (Real.pi / 5) := by dsimp [angle, distance]; ring
  intro p hleft hright
  apply separated_wheel_sectors_disjoint radius angle distance hr hlo hhi p
  · have h := p3_wheel_interior_canonical radius rotation i p hleft
    change InTriangleInterior p wheelOrigin (wheelRay radius angle) _ at h
    rw [hmid] at h
    exact h
  · have h := p3_wheel_interior_canonical radius rotation j p hright
    rw [hstart, hnext] at h
    exact h

theorem p3_wheel_periodic (radius rotation : ℝ) (i : ℕ) :
    p3WheelTriangle radius rotation (i + 10) = p3WheelTriangle radius rotation i := by
  have hb : ((2 * ((i + 10 : ℕ) : ℝ) - 1) * Real.pi) / 10 + rotation =
      (((2 * (i : ℝ) - 1) * Real.pi) / 10 + rotation) + 2 * Real.pi := by push_cast; ring
  have hc : ((2 * ((i + 10 : ℕ) : ℝ) + 1) * Real.pi) / 10 + rotation =
      (((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation) + 2 * Real.pi := by push_cast; ring
  unfold p3WheelTriangle
  simp only [Nat.add_mod, Nat.reduceMod, Nat.add_zero, Nat.mod_mod]
  rw [hb, hc]
  simp [wheelRay, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem p3_wheel_pairwise_disjoint (radius rotation : ℝ) (i j : ℕ) (hr : radius ≠ 0)
    (hi : i < 10) (hj : j < 10) (hne : i ≠ j) :
    ∀ p, InTriangleInterior p (p3WheelTriangle radius rotation i).a
      (p3WheelTriangle radius rotation i).b (p3WheelTriangle radius rotation i).c →
    InTriangleInterior p (p3WheelTriangle radius rotation j).a
      (p3WheelTriangle radius rotation j).b (p3WheelTriangle radius rotation j).c → False := by
  have ordered (a b : ℕ) (ha : a < 10) (hb : b < 10) (hab : a < b) :
      ∀ p, InTriangleInterior p (p3WheelTriangle radius rotation a).a
        (p3WheelTriangle radius rotation a).b (p3WheelTriangle radius rotation a).c →
      InTriangleInterior p (p3WheelTriangle radius rotation b).a
        (p3WheelTriangle radius rotation b).b (p3WheelTriangle radius rotation b).c → False := by
    by_cases h : b ≤ a + 5
    · exact p3_wheel_separated_disjoint radius rotation a b hr hab h
    · have hba : b < a + 10 := by omega
      have hgap : a + 10 ≤ b + 5 := by omega
      have h' := p3_wheel_separated_disjoint radius rotation b (a + 10) hr hba hgap
      rw [p3_wheel_periodic] at h'
      intro p hp hq
      exact h' p hq hp
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · exact ordered i j hi hj hij
  · intro p hp hq
    exact ordered j i hj hi hji p hq hp

theorem p2_wheel_interior_as_p3 (radius rotation : ℝ) (i : ℕ) (positive : Bool) (p : ℂ)
    (h : InTriangleInterior p (p2WheelTriangle radius rotation i positive).a
      (p2WheelTriangle radius rotation i positive).b
      (p2WheelTriangle radius rotation i positive).c) :
    InTriangleInterior p (p3WheelTriangle radius (rotation - Real.pi / 10)
        (2 * i + if positive then 1 else 0)).a
      (p3WheelTriangle radius (rotation - Real.pi / 10)
        (2 * i + if positive then 1 else 0)).b
      (p3WheelTriangle radius (rotation - Real.pi / 10)
        (2 * i + if positive then 1 else 0)).c := by
  cases positive
  · have hlo : ((2 * ((2 * i + 0 : ℕ) : ℝ) - 1) * Real.pi) / 10 +
        (rotation - Real.pi / 10) =
        (2 * Real.pi * (i : ℝ)) / 5 + rotation + -(Real.pi / 5) := by push_cast; ring
    have hhi : ((2 * ((2 * i + 0 : ℕ) : ℝ) + 1) * Real.pi) / 10 +
        (rotation - Real.pi / 10) = (2 * Real.pi * (i : ℝ)) / 5 + rotation := by
      push_cast; ring
    have hc : InTriangleInterior p wheelOrigin
        (wheelRay radius (((2 * ((2 * i + 0 : ℕ) : ℝ) - 1) * Real.pi) / 10 +
          (rotation - Real.pi / 10)))
        (wheelRay radius (((2 * ((2 * i + 0 : ℕ) : ℝ) + 1) * Real.pi) / 10 +
          (rotation - Real.pi / 10))) := by
      rw [hlo, hhi]
      change InTriangleInterior p (wheelRay radius ((2 * Real.pi * (i : ℝ)) / 5 + rotation))
        wheelOrigin (wheelRay radius ((2 * Real.pi * (i : ℝ)) / 5 + rotation +
          -(Real.pi / 5))) at h
      exact interior_rotate h
    simp only [Bool.false_eq_true, reduceIte]
    unfold p3WheelTriangle
    dsimp only
    split
    · exact interior_swap hc
    · exact hc
  · have hlo : ((2 * ((2 * i + 1 : ℕ) : ℝ) - 1) * Real.pi) / 10 +
        (rotation - Real.pi / 10) = (2 * Real.pi * (i : ℝ)) / 5 + rotation := by
      push_cast; ring
    have hhi : ((2 * ((2 * i + 1 : ℕ) : ℝ) + 1) * Real.pi) / 10 +
        (rotation - Real.pi / 10) =
        (2 * Real.pi * (i : ℝ)) / 5 + rotation + Real.pi / 5 := by push_cast; ring
    have hc : InTriangleInterior p wheelOrigin
        (wheelRay radius (((2 * ((2 * i + 1 : ℕ) : ℝ) - 1) * Real.pi) / 10 +
          (rotation - Real.pi / 10)))
        (wheelRay radius (((2 * ((2 * i + 1 : ℕ) : ℝ) + 1) * Real.pi) / 10 +
          (rotation - Real.pi / 10))) := by
      rw [hlo, hhi]
      change InTriangleInterior p (wheelRay radius ((2 * Real.pi * (i : ℝ)) / 5 + rotation))
        wheelOrigin (wheelRay radius ((2 * Real.pi * (i : ℝ)) / 5 + rotation +
          Real.pi / 5)) at h
      exact interior_swap (interior_rotate h)
    simp only [reduceIte]
    unfold p3WheelTriangle
    dsimp only
    split
    · exact interior_swap hc
    · exact hc

theorem p2_wheel_pairwise_disjoint (radius rotation : ℝ) (i j : ℕ) (a b : Bool)
    (hr : radius ≠ 0) (hi : i < 5) (hj : j < 5) (hne : i ≠ j ∨ a ≠ b) :
    ∀ p, InTriangleInterior p (p2WheelTriangle radius rotation i a).a
      (p2WheelTriangle radius rotation i a).b (p2WheelTriangle radius rotation i a).c →
    InTriangleInterior p (p2WheelTriangle radius rotation j b).a
      (p2WheelTriangle radius rotation j b).b (p2WheelTriangle radius rotation j b).c → False := by
  have hidx : 2 * i + (if a then 1 else 0) ≠ 2 * j + (if b then 1 else 0) := by
    cases a <;> cases b <;> simp_all <;> omega
  have hbi : 2 * i + (if a then 1 else 0) < 10 := by cases a <;> simp_all <;> omega
  have hbj : 2 * j + (if b then 1 else 0) < 10 := by cases b <;> simp_all <;> omega
  intro p hp hq
  exact p3_wheel_pairwise_disjoint radius (rotation - Real.pi / 10)
    (2 * i + if a then 1 else 0) (2 * j + if b then 1 else 0) hr hbi hbj hidx p
    (p2_wheel_interior_as_p3 radius rotation i a p hp)
    (p2_wheel_interior_as_p3 radius rotation j b p hq)

theorem p3_wheel_adjacent_disjoint (radius rotation : ℝ) (i : Nat) (hr : radius ≠ 0) :
    ∀ p, InTriangleInterior p (p3WheelTriangle radius rotation i).a
      (p3WheelTriangle radius rotation i).b (p3WheelTriangle radius rotation i).c →
    InTriangleInterior p (p3WheelTriangle radius rotation (i + 1)).a
      (p3WheelTriangle radius rotation (i + 1)).b
      (p3WheelTriangle radius rotation (i + 1)).c → False := by
  let angle := ((2 * (i : ℝ) - 1) * Real.pi) / 10 + rotation
  have hmid : ((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation =
      angle + Real.pi / 5 := by
    dsimp [angle]; ring
  have hnext : ((2 * ((i + 1 : Nat) : ℝ) + 1) * Real.pi) / 10 + rotation =
      angle + 2 * (Real.pi / 5) := by dsimp [angle]; push_cast; ring
  have hstart : ((2 * ((i + 1 : Nat) : ℝ) - 1) * Real.pi) / 10 + rotation =
      angle + Real.pi / 5 := by dsimp [angle]; push_cast; ring
  intro p hleft hright
  apply adjacent_wheel_sectors_disjoint radius angle hr p
  · have h := p3_wheel_interior_canonical radius rotation i p hleft
    change InTriangleInterior p wheelOrigin (wheelRay radius angle) _ at h
    rw [hmid] at h
    exact h
  · have h := p3_wheel_interior_canonical radius rotation (i + 1) p hright
    rw [hstart, hnext] at h
    exact h

theorem p3_wheel_closes (radius rotation : ℝ) :
    p3WheelTriangle radius rotation 10 = p3WheelTriangle radius rotation 0 := by
  have hb : ((2 * (10 : ℝ) - 1) * Real.pi) / 10 + rotation =
      (((2 * (0 : ℝ) - 1) * Real.pi) / 10 + rotation) + 2 * Real.pi := by ring
  have hc : ((2 * (10 : ℝ) + 1) * Real.pi) / 10 + rotation =
      (((2 * (0 : ℝ) + 1) * Real.pi) / 10 + rotation) + 2 * Real.pi := by ring
  simp only [p3WheelTriangle, Nat.reduceMod, ↓reduceIte, Nat.cast_ofNat]
  rw [hb, hc]
  simp [wheelRay, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem p3_wheel_closing_sectors_disjoint (radius rotation : ℝ) (hr : radius ≠ 0) :
    ∀ p, InTriangleInterior p (p3WheelTriangle radius rotation 9).a
      (p3WheelTriangle radius rotation 9).b (p3WheelTriangle radius rotation 9).c →
    InTriangleInterior p (p3WheelTriangle radius rotation 0).a
      (p3WheelTriangle radius rotation 0).b (p3WheelTriangle radius rotation 0).c → False := by
  have h := p3_wheel_adjacent_disjoint radius rotation 9 hr
  norm_num only at h
  rw [p3_wheel_closes] at h
  exact h

theorem p2_wheel_adjacent_axes_disjoint (radius rotation : ℝ) (i : ℕ) (hr : radius ≠ 0) :
    ∀ p, InTriangleInterior p (p2WheelTriangle radius rotation i true).a
      (p2WheelTriangle radius rotation i true).b (p2WheelTriangle radius rotation i true).c →
    InTriangleInterior p (p2WheelTriangle radius rotation (i + 1) false).a
      (p2WheelTriangle radius rotation (i + 1) false).b
      (p2WheelTriangle radius rotation (i + 1) false).c → False := by
  let angle := (2 * Real.pi * (i : ℝ)) / 5 + rotation
  have hnext : (2 * Real.pi * ((i + 1 : ℕ) : ℝ)) / 5 + rotation =
      angle + 2 * (Real.pi / 5) := by dsimp [angle]; push_cast; ring
  have hmid : (2 * Real.pi * ((i + 1 : ℕ) : ℝ)) / 5 + rotation + -(Real.pi / 5) =
      angle + Real.pi / 5 := by dsimp [angle]; push_cast; ring
  intro p hleft hright
  apply adjacent_wheel_sectors_disjoint radius angle hr p
  · change InTriangleInterior p (wheelRay radius angle) wheelOrigin
      (wheelRay radius (angle + Real.pi / 5)) at hleft
    exact interior_swap (interior_rotate hleft)
  · change InTriangleInterior p
      (wheelRay radius ((2 * Real.pi * ((i + 1 : ℕ) : ℝ)) / 5 + rotation))
      wheelOrigin
      (wheelRay radius ((2 * Real.pi * ((i + 1 : ℕ) : ℝ)) / 5 + rotation +
        -(Real.pi / 5))) at hright
    rw [hmid, hnext] at hright
    exact interior_rotate hright

theorem p2_wheel_closes (radius rotation : ℝ) :
    p2WheelTriangle radius rotation 5 false = p2WheelTriangle radius rotation 0 false := by
  have ha : (2 * Real.pi * (5 : ℝ)) / 5 + rotation =
      (2 * Real.pi * (0 : ℝ)) / 5 + rotation + 2 * Real.pi := by ring
  have hc : (2 * Real.pi * (5 : ℝ)) / 5 + rotation + -(Real.pi / 5) =
      ((2 * Real.pi * (0 : ℝ)) / 5 + rotation + -(Real.pi / 5)) + 2 * Real.pi := by ring
  simp only [p2WheelTriangle, Bool.false_eq_true, reduceIte, Nat.cast_ofNat]
  rw [hc, ha]
  simp [wheelRay, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem p2_wheel_closing_sectors_disjoint (radius rotation : ℝ) (hr : radius ≠ 0) :
    ∀ p, InTriangleInterior p (p2WheelTriangle radius rotation 4 true).a
      (p2WheelTriangle radius rotation 4 true).b (p2WheelTriangle radius rotation 4 true).c →
    InTriangleInterior p (p2WheelTriangle radius rotation 0 false).a
      (p2WheelTriangle radius rotation 0 false).b (p2WheelTriangle radius rotation 0 false).c →
    False := by
  have h := p2_wheel_adjacent_axes_disjoint radius rotation 4 hr
  norm_num only at h
  rw [p2_wheel_closes] at h
  exact h

theorem p3_wheel_adjacent_descendants_disjoint (radius rotation : ℝ) (i : ℕ)
    (hr : radius ≠ 0) {n m : ℕ} {x y : Triangle}
    (hx : DescendantAt (fun tri => p3Children tri inverseGoldenRatio) n
      (p3WheelTriangle radius rotation i) x)
    (hy : DescendantAt (fun tri => p3Children tri inverseGoldenRatio) m
      (p3WheelTriangle radius rotation (i + 1)) y) :
    ∀ p, InTriangleInterior p x.a x.b x.c →
      InTriangleInterior p y.a y.b y.c → False :=
  descendants_of_disjoint_interiors (fun tri => p3Children tri inverseGoldenRatio)
    (fun parent child p hm h => p3_step_interior parent child p inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hm h)
    hx hy (p3_wheel_adjacent_disjoint radius rotation i hr)

theorem p3_wheel_pairwise_descendants_disjoint (radius rotation : ℝ) (i j : ℕ)
    (hr : radius ≠ 0) (hi : i < 10) (hj : j < 10) (hne : i ≠ j)
    {n m : ℕ} {x y : Triangle}
    (hx : DescendantAt (fun tri => p3Children tri inverseGoldenRatio) n
      (p3WheelTriangle radius rotation i) x)
    (hy : DescendantAt (fun tri => p3Children tri inverseGoldenRatio) m
      (p3WheelTriangle radius rotation j) y) :
    ∀ p, InTriangleInterior p x.a x.b x.c → InTriangleInterior p y.a y.b y.c → False :=
  descendants_of_disjoint_interiors (fun tri => p3Children tri inverseGoldenRatio)
    (fun parent child p hm h => p3_step_interior parent child p inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hm h)
    hx hy (p3_wheel_pairwise_disjoint radius rotation i j hr hi hj hne)

theorem p2_wheel_pairwise_descendants_disjoint (radius rotation : ℝ) (i j : ℕ)
    (a b : Bool) (hr : radius ≠ 0) (hi : i < 5) (hj : j < 5)
    (hne : i ≠ j ∨ a ≠ b) {n m : ℕ} {x y : Triangle}
    (hx : DescendantAt (fun tri => p2Children tri inverseGoldenRatio) n
      (p2WheelTriangle radius rotation i a) x)
    (hy : DescendantAt (fun tri => p2Children tri inverseGoldenRatio) m
      (p2WheelTriangle radius rotation j b) y) :
    ∀ p, InTriangleInterior p x.a x.b x.c → InTriangleInterior p y.a y.b y.c → False :=
  descendants_of_disjoint_interiors (fun tri => p2Children tri inverseGoldenRatio)
    (fun parent child p hm h => p2_step_interior parent child p inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hm h)
    hx hy (p2_wheel_pairwise_disjoint radius rotation i j a b hr hi hj hne)

theorem p2_wheel_adjacent_axes_descendants_disjoint (radius rotation : ℝ) (i : ℕ)
    (hr : radius ≠ 0) {n m : ℕ} {x y : Triangle}
    (hx : DescendantAt (fun tri => p2Children tri inverseGoldenRatio) n
      (p2WheelTriangle radius rotation i true) x)
    (hy : DescendantAt (fun tri => p2Children tri inverseGoldenRatio) m
      (p2WheelTriangle radius rotation (i + 1) false) y) :
    ∀ p, InTriangleInterior p x.a x.b x.c →
      InTriangleInterior p y.a y.b y.c → False :=
  descendants_of_disjoint_interiors (fun tri => p2Children tri inverseGoldenRatio)
    (fun parent child p hm h => p2_step_interior parent child p inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hm h)
    hx hy (p2_wheel_adjacent_axes_disjoint radius rotation i hr)

theorem p2_wheel_same_axis_descendants_disjoint (radius rotation : ℝ) (i : ℕ)
    (hr : radius ≠ 0) {n m : ℕ} {x y : Triangle}
    (hx : DescendantAt (fun tri => p2Children tri inverseGoldenRatio) n
      (p2WheelTriangle radius rotation i true) x)
    (hy : DescendantAt (fun tri => p2Children tri inverseGoldenRatio) m
      (p2WheelTriangle radius rotation i false) y) :
    ∀ p, InTriangleInterior p x.a x.b x.c →
      InTriangleInterior p y.a y.b y.c → False :=
  descendants_of_disjoint_interiors (fun tri => p2Children tri inverseGoldenRatio)
    (fun parent child p hm h => p2_step_interior parent child p inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hm h)
    hx hy (p2_wheel_same_axis_disjoint radius rotation i hr)

theorem p2_wheel_finite_levels_disjoint (radius rotation : ℝ) (i : ℕ)
    (positive : Bool) (hr : radius ≠ 0) :
    ∀ n x y,
      DescendantAt (fun tri => p2Children tri inverseGoldenRatio) n
        (p2WheelTriangle radius rotation i positive) x →
      DescendantAt (fun tri => p2Children tri inverseGoldenRatio) n
        (p2WheelTriangle radius rotation i positive) y → x ≠ y →
      ∀ p, InTriangleInterior p x.a x.b x.c →
        InTriangleInterior p y.a y.b y.c → False :=
  p2_finite_levels_disjoint _ inverseGoldenRatio inverse_golden_ratio_range.1
    inverse_golden_ratio_range.2 (p2_wheel_nondegenerate radius rotation i positive hr)

theorem p3_wheel_finite_levels_disjoint (radius rotation : ℝ) (i : ℕ)
    (hr : radius ≠ 0) :
    ∀ n x y,
      DescendantAt (fun tri => p3Children tri inverseGoldenRatio) n
        (p3WheelTriangle radius rotation i) x →
      DescendantAt (fun tri => p3Children tri inverseGoldenRatio) n
        (p3WheelTriangle radius rotation i) y → x ≠ y →
      ∀ p, InTriangleInterior p x.a x.b x.c →
        InTriangleInterior p y.a y.b y.c → False :=
  p3_finite_levels_disjoint _ inverseGoldenRatio inverse_golden_ratio_range.1
    inverse_golden_ratio_range.2 (p3_wheel_nondegenerate radius rotation i hr)

theorem p3_wheel_patch_disjoint (radius rotation : ℝ) (i j : ℕ) (hr : radius ≠ 0)
    (hi : i < 10) (hj : j < 10) {n : ℕ} {x y : Triangle}
    (hx : DescendantAt (fun tri => p3Children tri inverseGoldenRatio) n
      (p3WheelTriangle radius rotation i) x)
    (hy : DescendantAt (fun tri => p3Children tri inverseGoldenRatio) n
      (p3WheelTriangle radius rotation j) y) (hne : x ≠ y) :
    ∀ p, InTriangleInterior p x.a x.b x.c → InTriangleInterior p y.a y.b y.c → False := by
  by_cases hij : i = j
  · subst j
    exact p3_wheel_finite_levels_disjoint radius rotation i hr n x y hx hy hne
  · exact p3_wheel_pairwise_descendants_disjoint radius rotation i j hr hi hj hij hx hy

theorem p2_wheel_patch_disjoint (radius rotation : ℝ) (i j : ℕ) (a b : Bool) (hr : radius ≠ 0)
    (hi : i < 5) (hj : j < 5) {n : ℕ} {x y : Triangle}
    (hx : DescendantAt (fun tri => p2Children tri inverseGoldenRatio) n
      (p2WheelTriangle radius rotation i a) x)
    (hy : DescendantAt (fun tri => p2Children tri inverseGoldenRatio) n
      (p2WheelTriangle radius rotation j b) y) (hne : x ≠ y) :
    ∀ p, InTriangleInterior p x.a x.b x.c → InTriangleInterior p y.a y.b y.c → False := by
  by_cases hij : i = j
  · subst j
    by_cases hab : a = b
    · subst b
      exact p2_wheel_finite_levels_disjoint radius rotation i a hr n x y hx hy hne
    · exact p2_wheel_pairwise_descendants_disjoint radius rotation i i a b hr hi hj
        (Or.inr hab) hx hy
  · exact p2_wheel_pairwise_descendants_disjoint radius rotation i j a b hr hi hj
      (Or.inl hij) hx hy

end Tessella.Proofs
