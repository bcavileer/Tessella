module

public import Tessella.Proofs.Tilings.Penrose.Substitution.Wheel
import Mathlib.Analysis.SpecialFunctions.Complex.Arg


/-!
# Tessella.Proofs.Tilings.Penrose.Substitution.WheelCoverage

* **Assurance tier:** Exact model (Mathlib proof).
* **Proof boundary:** Proves properties of the exact mathematical model under standard axioms; does not verify host {name}`Float` pruning or rendering.
-/

public section

namespace Tessella.Proofs

theorem point_polar (p : ℂ) : ∃ distance theta : ℝ,
    0 ≤ distance ∧ distance ^ 2 = p.re ^ 2 + p.im ^ 2 ∧
      wheelRay distance theta = p := by
  let z : ℂ := ⟨p.re, p.im⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [z]
    ring
  · have hx : ‖z‖ * Real.cos z.arg = p.re := Complex.norm_mul_cos_arg z
    have hy : ‖z‖ * Real.sin z.arg = p.im := Complex.norm_mul_sin_arg z
    cases p with
    | mk x y =>
      simp only [wheelRay]
      dsimp only at hx hy
      rw [hx, hy]

theorem p3_wheel_covers_disk (radius rotation : ℝ) (p : ℂ) (hr : 0 < radius)
    (hp : p.re ^ 2 + p.im ^ 2 ≤ ((9 / 10 : ℝ) * radius) ^ 2) :
    ∃ i : ℕ, i < 10 ∧ InTriangle p (p3WheelTriangle radius rotation i).a
      (p3WheelTriangle radius rotation i).b (p3WheelTriangle radius rotation i).c := by
  obtain ⟨distance, theta, hd, heq, hpoint⟩ := point_polar p
  have hbound : distance ≤ (9 / 10 : ℝ) * radius := by nlinarith
  obtain ⟨i, hi, hmem⟩ := p3_wheel_covers_polar radius distance rotation theta hr hd hbound
  rw [hpoint] at hmem
  exact ⟨i, hi, hmem⟩

theorem p2_wheel_covers_disk (radius rotation : ℝ) (p : ℂ) (hr : 0 < radius)
    (hp : p.re ^ 2 + p.im ^ 2 ≤ ((9 / 10 : ℝ) * radius) ^ 2) :
    ∃ (i : ℕ) (positive : Bool), i < 5 ∧ InTriangle p
      (p2WheelTriangle radius rotation i positive).a (p2WheelTriangle radius rotation i positive).b
      (p2WheelTriangle radius rotation i positive).c := by
  obtain ⟨distance, theta, hd, heq, hpoint⟩ := point_polar p
  have hbound : distance ≤ (9 / 10 : ℝ) * radius := by nlinarith
  obtain ⟨i, positive, hi, hmem⟩ :=
    p2_wheel_covers_polar radius distance rotation theta hr hd hbound
  rw [hpoint] at hmem
  exact ⟨i, positive, hi, hmem⟩

theorem p3_pruned_wheel_covers_disk (radius rotation : ℝ) (p : ℂ) (target : Box) (n : ℕ)
    (hr : 0 < radius) (hp : p.re ^ 2 + p.im ^ 2 ≤ ((9 / 10 : ℝ) * radius) ^ 2)
    (ht : InBox p target) :
    ∃ i child, i < 10 ∧ DescendantAt
      (prunedChildren (fun tri => p3Children tri inverseGoldenRatio) target) n
      (p3WheelTriangle radius rotation i) child ∧ InTriangle p child.a child.b child.c := by
  obtain ⟨i, hi, hmem⟩ := p3_wheel_covers_disk radius rotation p hr hp
  obtain ⟨child, hdesc, hchild⟩ := p3_pruned_finite_levels_cover _ target p inverseGoldenRatio
    inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hmem ht n
  exact ⟨i, child, hi, hdesc, hchild⟩

theorem p2_pruned_wheel_covers_disk (radius rotation : ℝ) (p : ℂ) (target : Box) (n : ℕ)
    (hr : 0 < radius) (hp : p.re ^ 2 + p.im ^ 2 ≤ ((9 / 10 : ℝ) * radius) ^ 2)
    (ht : InBox p target) :
    ∃ i positive child, i < 5 ∧ DescendantAt
      (prunedChildren (fun tri => p2Children tri inverseGoldenRatio) target) n
      (p2WheelTriangle radius rotation i positive) child ∧ InTriangle p child.a child.b child.c := by
  obtain ⟨i, positive, hi, hmem⟩ := p2_wheel_covers_disk radius rotation p hr hp
  obtain ⟨child, hdesc, hchild⟩ := p2_pruned_finite_levels_cover _ target p inverseGoldenRatio
    inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hmem ht n
  exact ⟨i, positive, child, hi, hdesc, hchild⟩

theorem square_le_max_endpoint_squares (a x b : ℝ) (ha : a ≤ x) (hb : x ≤ b) :
    x ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  by_cases h : 0 ≤ x
  · have hprod := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b + x by linarith)
    have hm := le_max_right (a ^ 2) (b ^ 2)
    nlinarith
  · have hprod := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ -a - x by linarith)
    have hm := le_max_left (a ^ 2) (b ^ 2)
    nlinarith

theorem box_in_disk_of_corners (box : Box) (p : ℂ) (radius : ℝ) (hp : InBox p box)
    (h00 : box.minX ^ 2 + box.minY ^ 2 ≤ radius ^ 2)
    (h01 : box.minX ^ 2 + box.maxY ^ 2 ≤ radius ^ 2)
    (h10 : box.maxX ^ 2 + box.minY ^ 2 ≤ radius ^ 2)
    (h11 : box.maxX ^ 2 + box.maxY ^ 2 ≤ radius ^ 2) :
    p.re ^ 2 + p.im ^ 2 ≤ radius ^ 2 := by
  rcases hp with ⟨hx0, hx1, hy0, hy1⟩
  have hx := square_le_max_endpoint_squares box.minX p.re box.maxX hx0 hx1
  have hy := square_le_max_endpoint_squares box.minY p.im box.maxY hy0 hy1
  rcases le_total (box.minX ^ 2) (box.maxX ^ 2) with hxle | hxge <;>
    rcases le_total (box.minY ^ 2) (box.maxY ^ 2) with hyle | hyge
  · rw [max_eq_right hxle] at hx
    rw [max_eq_right hyle] at hy
    linarith
  · rw [max_eq_right hxle] at hx
    rw [max_eq_left hyge] at hy
    linarith
  · rw [max_eq_left hxge] at hx
    rw [max_eq_right hyle] at hy
    linarith
  · rw [max_eq_left hxge] at hx
    rw [max_eq_left hyge] at hy
    linarith

theorem p3_pruned_wheel_covers_box (radius rotation : ℝ) (target : Box) (n : ℕ)
    (hr : 0 < radius)
    (h00 : target.minX ^ 2 + target.minY ^ 2 ≤ ((9 / 10 : ℝ) * radius) ^ 2)
    (h01 : target.minX ^ 2 + target.maxY ^ 2 ≤ ((9 / 10 : ℝ) * radius) ^ 2)
    (h10 : target.maxX ^ 2 + target.minY ^ 2 ≤ ((9 / 10 : ℝ) * radius) ^ 2)
    (h11 : target.maxX ^ 2 + target.maxY ^ 2 ≤ ((9 / 10 : ℝ) * radius) ^ 2) :
    ∀ p, InBox p target → ∃ i child, i < 10 ∧ DescendantAt
      (prunedChildren (fun tri => p3Children tri inverseGoldenRatio) target) n
      (p3WheelTriangle radius rotation i) child ∧ InTriangle p child.a child.b child.c := by
  intro p hp
  apply p3_pruned_wheel_covers_disk radius rotation p target n hr
  · exact box_in_disk_of_corners target p _ hp h00 h01 h10 h11
  · exact hp

theorem p2_pruned_wheel_covers_box (radius rotation : ℝ) (target : Box) (n : ℕ)
    (hr : 0 < radius)
    (h00 : target.minX ^ 2 + target.minY ^ 2 ≤ ((9 / 10 : ℝ) * radius) ^ 2)
    (h01 : target.minX ^ 2 + target.maxY ^ 2 ≤ ((9 / 10 : ℝ) * radius) ^ 2)
    (h10 : target.maxX ^ 2 + target.minY ^ 2 ≤ ((9 / 10 : ℝ) * radius) ^ 2)
    (h11 : target.maxX ^ 2 + target.maxY ^ 2 ≤ ((9 / 10 : ℝ) * radius) ^ 2) :
    ∀ p, InBox p target → ∃ i positive child, i < 5 ∧ DescendantAt
      (prunedChildren (fun tri => p2Children tri inverseGoldenRatio) target) n
      (p2WheelTriangle radius rotation i positive) child ∧ InTriangle p child.a child.b child.c := by
  intro p hp
  apply p2_pruned_wheel_covers_disk radius rotation p target n hr
  · exact box_in_disk_of_corners target p _ hp h00 h01 h10 h11
  · exact hp

end Tessella.Proofs
