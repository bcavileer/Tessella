module

public import Tessella.Proofs.Lattices.E8.ElserSloane.Core

/-! # Quantitative bounds for the accepted icosian point set -/

public section

namespace Tessella.Exact.ElserSloane

open Matrix

theorem physical_zero : Icosian.toQuaternion Icosian.zero = 0 := by
  apply Quaternion.ext
  all_goals norm_num [Icosian.toQuaternion, Icosian.numerator, Icosian.zero, Phi4.zero,
    ZPhi.toReal_add', ZPhi.toReal_sub', ZPhi.toReal_mul', ZPhi.toReal_zero']

theorem internalQuaternion_zero : internalQuaternion Icosian.zero = 0 := by
  apply Quaternion.ext
  all_goals norm_num [internalQuaternion, Icosian.numerator, Icosian.zero, Phi4.zero,
    ZPhi.toConjugateReal_add', toConjugateReal_sub, ZPhi.toConjugateReal_mul',
    toConjugateReal_zero]

theorem internalQuaternion_normSq (x : Icosian) :
    Quaternion.normSq (internalQuaternion x) = ZPhi.toConjugateReal (Icosian.norm x) := by
  have h := congrArg ZPhi.toConjugateReal (Icosian.numerator_norm x)
  simp only [Phi4.dot, ZPhi.toConjugateReal_add', ZPhi.toConjugateReal_mul',
    toConjugateReal_ofInt, Int.cast_ofNat] at h
  simp only [Quaternion.normSq_def', internalQuaternion]
  nlinarith [h]

theorem physical_sub (x y : Icosian) :
    Icosian.toQuaternion (Icosian.sub x y) = Icosian.toQuaternion x - Icosian.toQuaternion y := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  rcases y with ⟨⟨e, f, g, h⟩⟩
  apply Quaternion.ext
  all_goals simp only [Icosian.toQuaternion, Icosian.sub, Icosian.add, Icosian.neg,
    Icosian.numerator, Phi4.add, Phi4.neg, ZPhi.toReal_add', ZPhi.toReal_neg',
    ZPhi.toReal_sub', ZPhi.toReal_mul', QuaternionAlgebra.re_sub,
    QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub]
  all_goals ring

theorem internalPoint_sub (x y : Icosian) :
    internalPoint (Icosian.sub x y) = internalPoint x - internalPoint y := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  rcases y with ⟨⟨e, f, g, h⟩⟩
  ext i
  fin_cases i <;>
    simp only [internalPoint, Icosian.sub, Icosian.add, Icosian.neg,
      Icosian.numerator, Phi4.add, Phi4.neg, ZPhi.toConjugateReal_add', toConjugateReal_neg,
      toConjugateReal_sub, ZPhi.toConjugateReal_mul'] <;>
    norm_num <;> ring

theorem norm_product_integral (x : Icosian) :
    Quaternion.normSq (Icosian.toQuaternion x) * Quaternion.normSq (internalQuaternion x) =
      ((Icosian.norm x).a ^ 2 + (Icosian.norm x).a * (Icosian.norm x).b -
        (Icosian.norm x).b ^ 2 : ℤ) := by
  rw [Icosian.quaternion_normSq, Icosian.physicalNormSq_eq, internalQuaternion_normSq]
  simp only [ZPhi.toConjugateReal, ZPhi.toReal_conj]
  simp only [ZPhi.toReal]
  push_cast
  ring_nf
  rw [ZPhi.golden_sq]
  ring

theorem weighted_norm_eq (x : Icosian) :
    Icosian.weightedInner x x = 2 * ((Icosian.norm x).a : ℝ) := by
  rw [Icosian.weightedInner_eq, Icosian.numerator_norm, ZPhi.mul_a]
  norm_num [ZPhi.ofInt]
  ring

theorem weighted_norm_lower_bound (x : Icosian) (hx : x ≠ Icosian.zero) :
    2 ≤ Icosian.weightedInner x x := by
  have hp : 0 < ZPhi.toReal (Icosian.norm x) := by
    rw [← Icosian.physicalNormSq_eq, ← Icosian.quaternion_normSq]
    apply lt_of_le_of_ne Quaternion.normSq_nonneg
    intro he
    exact hx (Icosian.toQuaternion_injective
      ((Quaternion.normSq_eq_zero.mp he.symm).trans physical_zero.symm))
  have hi : 0 ≤ ZPhi.toConjugateReal (Icosian.norm x) := by
    rw [← internalQuaternion_normSq]
    exact Quaternion.normSq_nonneg
  have hs : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ (√5 : ℝ) := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) < √5 := by nlinarith
  have hw : 0 < (1 - 1 / √5 : ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hs1)
  have ht := ZPhi.weighted_trace (Icosian.norm x)
  have ha : 0 < ((Icosian.norm x).a : ℝ) := by
    nlinarith [mul_pos hw hp, mul_nonneg (by positivity : 0 ≤ (1 + 1 / √5 : ℝ)) hi]
  have ha' : 1 ≤ (Icosian.norm x).a := by
    have : 0 < (Icosian.norm x).a := by exact_mod_cast ha
    omega
  rw [weighted_norm_eq]
  exact_mod_cast (show 2 ≤ 2 * (Icosian.norm x).a by omega)

theorem norm_product_lower_bound (x : Icosian) (hx : x ≠ Icosian.zero) :
    1 ≤ Quaternion.normSq (Icosian.toQuaternion x) *
      Quaternion.normSq (internalQuaternion x) := by
  have hp : 0 < Quaternion.normSq (Icosian.toQuaternion x) := by
    apply lt_of_le_of_ne Quaternion.normSq_nonneg
    intro he
    have hz := Quaternion.normSq_eq_zero.mp he.symm
    exact hx (Icosian.toQuaternion_injective (hz.trans physical_zero.symm))
  have hi : 0 < Quaternion.normSq (internalQuaternion x) := by
    apply lt_of_le_of_ne Quaternion.normSq_nonneg
    intro he
    have hz := Quaternion.normSq_eq_zero.mp he.symm
    have hv' : internalPoint x = internalPoint Icosian.zero := by
      rw [internalPoint_eq_quaternionVector, internalPoint_eq_quaternionVector,
        internalQuaternion_zero, hz]
    exact hx (internalPoint_injective hv')
  have hprod := mul_pos hp hi
  rw [norm_product_integral] at hprod ⊢
  have hn : 0 < (Icosian.norm x).a ^ 2 + (Icosian.norm x).a * (Icosian.norm x).b -
      (Icosian.norm x).b ^ 2 := by exact_mod_cast hprod
  exact_mod_cast (show 1 ≤ (Icosian.norm x).a ^ 2 +
    (Icosian.norm x).a * (Icosian.norm x).b - (Icosian.norm x).b ^ 2 by omega)

theorem internal_normSq_eq (x : Icosian) :
    Quaternion.normSq (internalQuaternion x) = internalPoint x ⬝ᵥ internalPoint x := by
  norm_num [Quaternion.normSq_def', internalQuaternion, internalPoint, dotProduct,
    Fin.sum_univ_succ]
  ring

theorem internal_difference_bound (radius : ZPhi) (x y : Icosian)
    (_hr : 0 < ZPhi.toReal radius) (hx : accepted radius x = true)
    (hy : accepted radius y = true) :
    Quaternion.normSq (internalQuaternion (Icosian.sub x y)) <
      16 * ZPhi.toReal radius ^ 2 := by
  have hc (i : Fin 4) :
      (internalPoint (Icosian.sub x y) i) ^ 2 < 4 * ZPhi.toReal radius ^ 2 := by
    have hxi := window_coord_bounds _ _ ((accepted_iff _ _).mp hx) i
    have hyi := window_coord_bounds _ _ ((accepted_iff _ _).mp hy) i
    rw [internalPoint_sub]
    simp only [Pi.sub_apply]
    have h1 : 0 < 2 * ZPhi.toReal radius - (internalPoint x i - internalPoint y i) := by
      linarith
    have h2 : 0 < 2 * ZPhi.toReal radius + (internalPoint x i - internalPoint y i) := by
      linarith
    nlinarith [mul_pos h1 h2]
  rw [internal_normSq_eq]
  norm_num [dotProduct, Fin.sum_univ_succ]
  nlinarith [hc 0, hc 1, hc 2, hc 3]

/-- An explicit separation in normalized physical coordinates, for every positive window radius. -/
@[expose] noncomputable def separation (radius : ZPhi) : ℝ := 1 / (4 * ZPhi.toReal radius)

theorem separation_pos (radius : ZPhi) (hr : 0 < ZPhi.toReal radius) : 0 < separation radius :=
  div_pos (by norm_num) (by positivity)

theorem uniform_discreteness (radius : ZPhi) (hr : 0 < ZPhi.toReal radius)
    (p q : Quaternion ℝ) (hp : p ∈ pointSet radius) (hq : q ∈ pointSet radius)
    (hpq : p ≠ q) : separation radius ≤ dist p q := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, rfl⟩ := hq
  have hz : Icosian.sub x y ≠ Icosian.zero := by
    intro he
    have hh := congrArg Icosian.toQuaternion he
    rw [physical_sub, physical_zero, sub_eq_zero] at hh
    exact hpq hh
  have hprod := norm_product_lower_bound _ hz
  have hi := internal_difference_bound radius x y hr hx hy
  have hp0 := Quaternion.normSq_nonneg (a := Icosian.toQuaternion (Icosian.sub x y))
  have hb : 1 ≤ Quaternion.normSq (Icosian.toQuaternion (Icosian.sub x y)) *
      (16 * ZPhi.toReal radius ^ 2) := by
    nlinarith [mul_nonneg hp0 (show 0 ≤ 16 * ZPhi.toReal radius ^ 2 -
      Quaternion.normSq (internalQuaternion (Icosian.sub x y)) by linarith)]
  rw [physical_sub, Quaternion.normSq_eq_norm_mul_self] at hb
  rw [dist_eq_norm, separation]
  apply (div_le_iff₀ (by positivity : 0 < 4 * ZPhi.toReal radius)).mpr
  nlinarith [norm_nonneg (Icosian.toQuaternion x - Icosian.toQuaternion y),
    mul_nonneg (le_of_lt hr)
      (norm_nonneg (Icosian.toQuaternion x - Icosian.toQuaternion y))]

end Tessella.Exact.ElserSloane
