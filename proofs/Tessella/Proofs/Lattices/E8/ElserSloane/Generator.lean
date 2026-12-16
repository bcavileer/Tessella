module

public import Tessella.Proofs.Lattices.E8.ElserSloane.Density

/-! # Completeness of the finite physical-box query -/

public section

namespace Tessella.Exact.ElserSloane

open Matrix

theorem inPhysicalBox_iff (bound : ℕ) (x : Icosian) :
    inPhysicalBox bound x = true ↔
      ∀ i : Fin 4, |quaternionVector (Icosian.toQuaternion x) i| < (bound : ℝ) := by
  simp only [inPhysicalBox, List.all_eq_true, Bool.and_eq_true, isPositive_iff]
  constructor
  · intro h i
    have hc (z : ZPhi) (hz : z ∈ coordinateList (Icosian.numerator x)) :
        |ZPhi.toReal z / 2| < (bound : ℝ) := by
      have hh := h z hz
      simp only [ZPhi.toReal_sub', ZPhi.toReal_add', ZPhi.toReal_ofInt] at hh
      push_cast at hh
      apply abs_lt.mpr
      constructor <;> linarith
    fin_cases i <;>
      norm_num [quaternionVector, Icosian.toQuaternion] <;>
      apply hc <;> simp only [coordinateList, List.mem_cons, List.not_mem_nil, or_false] <;> tauto
  · intro h z hz
    simp only [coordinateList, List.mem_cons, List.not_mem_nil, or_false] at hz
    have hc : |ZPhi.toReal z / 2| < (bound : ℝ) := by
      rcases hz with rfl | rfl | rfl | rfl
      · simpa [quaternionVector, Icosian.toQuaternion] using h 0
      · simpa [quaternionVector, Icosian.toQuaternion] using h 1
      · simpa [quaternionVector, Icosian.toQuaternion] using h 2
      · simpa [quaternionVector, Icosian.toQuaternion] using h 3
    simp only [ZPhi.toReal_sub', ZPhi.toReal_add', ZPhi.toReal_ofInt]
    push_cast
    have hh := abs_lt.mp hc
    constructor <;> linarith

theorem scalar_coordinate_bounds (z : ZPhi) (b r : ℝ) (_hb : 0 ≤ b) (_hr : 0 ≤ r)
    (hp : |ZPhi.toReal z| < 2 * b) (hi : |ZPhi.toConjugateReal z| < 2 * r) :
    |(z.a : ℝ)| < 10 * (b + r + 1) ∧ |(z.b : ℝ)| < 10 * (b + r + 1) := by
  have hg := golden_bounds
  have hp' := abs_lt.mp hp
  have hi' := abs_lt.mp hi
  simp only [ZPhi.toReal] at hp'
  simp only [ZPhi.toConjugateReal, ZPhi.toReal_conj] at hi'
  have hzb : |(z.b : ℝ)| ≤ 2 * (b + r) := by
    by_cases hz : 0 ≤ (z.b : ℝ)
    · rw [abs_of_nonneg hz]
      nlinarith [mul_nonneg (show 0 ≤ 2 * ZPhi.golden - 2 by linarith) hz]
    · rw [abs_of_neg (lt_of_not_ge hz)]
      nlinarith [mul_nonneg (show 0 ≤ 2 * ZPhi.golden - 2 by linarith)
        (show 0 ≤ -(z.b : ℝ) by linarith)]
  have hza : |(z.a : ℝ)| ≤ |ZPhi.toReal z| + |(z.b : ℝ)| * ZPhi.golden := by
    calc
      _ = |ZPhi.toReal z - (z.b : ℝ) * ZPhi.golden| := by
        simp only [ZPhi.toReal]; ring_nf
      _ ≤ |ZPhi.toReal z| + |(z.b : ℝ) * ZPhi.golden| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_of_pos (by linarith : 0 < ZPhi.golden)]
  have hm := mul_le_mul_of_nonneg_right hzb (show 0 ≤ ZPhi.golden by linarith)
  have hm' := mul_nonneg (show 0 ≤ 2 - ZPhi.golden by linarith)
    (show 0 ≤ b + r by linarith)
  constructor <;> nlinarith

theorem radius_height_bound (radius : ZPhi) :
    ZPhi.toReal radius ≤ (radius.a.natAbs + 2 * radius.b.natAbs : ℕ) := by
  have ha : (radius.a : ℝ) ≤ radius.a.natAbs := by
    have hh : |(radius.a : ℝ)| = (radius.a.natAbs : ℝ) := by
      simpa only [Int.cast_abs, Int.cast_natCast] using
        congrArg (fun z : ℤ ↦ (z : ℝ)) (Int.natCast_natAbs radius.a).symm
    exact hh ▸ le_abs_self (radius.a : ℝ)
  have hb : |(radius.b : ℝ)| = (radius.b.natAbs : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_natCast] using
      congrArg (fun z : ℤ ↦ (z : ℝ)) (Int.natCast_natAbs radius.b).symm
  have h := le_abs_self (radius.b : ℝ)
  rw [hb] at h
  have hg := golden_bounds
  have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ ZPhi.golden by linarith)
  have hmul' := mul_nonneg (show 0 ≤ 2 - ZPhi.golden by linarith)
    (Nat.cast_nonneg (α := ℝ) radius.b.natAbs)
  simp only [ZPhi.toReal]
  push_cast
  nlinarith

theorem accepted_box_basis_bound (radius : ZPhi) (bound : ℕ) (x : Icosian)
    (hx : accepted radius x = true) (hb : inPhysicalBox bound x = true) :
    x ∈ basisCandidates (queryBound radius bound) := by
  have hw := (accepted_iff radius x).mp hx
  have hr : 0 < ZPhi.toReal radius := by
    have h := window_coord_bounds _ _ hw 0
    linarith
  have hheight := radius_height_bound radius
  push_cast at hheight
  have hn (z : ZPhi) (hz : z ∈ coordinateList (Icosian.numerator x)) :
      (-(10 * (bound + radius.a.natAbs + 2 * radius.b.natAbs + 1) : ℤ) < z.a ∧
        z.a < 10 * (bound + radius.a.natAbs + 2 * radius.b.natAbs + 1)) ∧
      (-(10 * (bound + radius.a.natAbs + 2 * radius.b.natAbs + 1) : ℤ) < z.b ∧
        z.b < 10 * (bound + radius.a.natAbs + 2 * radius.b.natAbs + 1)) := by
    have hphysical := List.all_eq_true.mp hb z hz
    simp only [Bool.and_eq_true, isPositive_iff, ZPhi.toReal_sub', ZPhi.toReal_add',
      ZPhi.toReal_ofInt] at hphysical
    push_cast at hphysical
    have hp : |ZPhi.toReal z| < 2 * (bound : ℝ) :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hi : |ZPhi.toConjugateReal z| < 2 * ZPhi.toReal radius := by
      have hc (i : Fin 4) := window_coord_bounds _ _ hw i
      simp only [coordinateList, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      all_goals
        first
        | have h := hc 0
          norm_num [internalPoint] at h
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        | have h := hc 1
          norm_num [internalPoint] at h
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        | have h := hc 2
          norm_num [internalPoint] at h
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        | have h := hc 3
          norm_num [internalPoint] at h
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hs := scalar_coordinate_bounds z bound (ZPhi.toReal radius) (by positivity)
      (le_of_lt hr) hp hi
    have hsa := abs_lt.mp hs.1
    have hsb := abs_lt.mp hs.2
    have hbound : 10 * ((bound : ℝ) + ZPhi.toReal radius + 1) ≤
        (10 * (bound + radius.a.natAbs + 2 * radius.b.natAbs + 1) : ℕ) := by
      push_cast
      linarith
    let limit : ℕ := 10 * (bound + radius.a.natAbs + 2 * radius.b.natAbs + 1)
    have ha : |(z.a : ℝ)| < (limit : ℝ) := hs.1.trans_le hbound
    have hb' : |(z.b : ℝ)| < (limit : ℝ) := hs.2.trans_le hbound
    change (-(limit : ℤ) < z.a ∧ z.a < (limit : ℤ)) ∧
      (-(limit : ℤ) < z.b ∧ z.b < (limit : ℤ))
    constructor
    · constructor
      · apply (Int.cast_lt (R := ℝ)).mp
        simpa only [Int.cast_neg, Int.cast_natCast] using (abs_lt.mp ha).1
      · apply (Int.cast_lt (R := ℝ)).mp
        simpa only [Int.cast_natCast] using (abs_lt.mp ha).2
    · constructor
      · apply (Int.cast_lt (R := ℝ)).mp
        simpa only [Int.cast_neg, Int.cast_natCast] using (abs_lt.mp hb').1
      · apply (Int.cast_lt (R := ℝ)).mp
        simpa only [Int.cast_natCast] using (abs_lt.mp hb').2
  rcases x with ⟨⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, ⟨g, h⟩⟩⟩
  have hn0 := hn (Icosian.numerator ⟨⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩⟩).c0
    (by simp [coordinateList])
  have hn1 := hn (Icosian.numerator ⟨⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩⟩).c1
    (by simp [coordinateList])
  have hn2 := hn (Icosian.numerator ⟨⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩⟩).c2
    (by simp [coordinateList])
  have hn3 := hn (Icosian.numerator ⟨⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩⟩).c3
    (by simp [coordinateList])
  norm_num [Icosian.numerator, ZPhi.ofInt, ZPhi.one, ZPhi.phi, ZPhi.add_a, ZPhi.add_b,
    ZPhi.sub_a, ZPhi.sub_b, ZPhi.mul_a, ZPhi.mul_b] at hn0 hn1 hn2 hn3
  simp only [mem_basisCandidates_iff, mem_scalarCandidates_iff, queryBound]
  norm_num
  omega

theorem mem_generateBox_iff (radius : ZPhi) (bound : ℕ) (x : Icosian) :
    x ∈ generateBox radius bound ↔
      accepted radius x = true ∧ inPhysicalBox bound x = true := by
  constructor
  · exact generateBox_sound radius bound x
  · intro hx
    have hb : bound ≠ 0 := by
      intro h
      have hi := (inPhysicalBox_iff bound x).mp hx.2 0
      rw [h, Nat.cast_zero] at hi
      exact (not_lt_of_ge (abs_nonneg _)) hi
    simp only [generateBox, ite_eq_right hb, List.mem_filter, Bool.and_eq_true]
    exact ⟨accepted_box_basis_bound radius bound x hx.1 hx.2, hx⟩

end Tessella.Exact.ElserSloane
