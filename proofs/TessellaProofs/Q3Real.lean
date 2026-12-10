module

public import TessellaExact.Q3
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Ring

public section

namespace TessellaExact.Q3

noncomputable def toReal (x : Q3) : ℝ :=
  ((x.a : ℝ) + (x.b : ℝ) * √3) / 2

end TessellaExact.Q3

namespace TessellaProofs

open TessellaExact

theorem Q3.toReal_ofInt (a : Int) :
    (Q3.ofInt a).toReal = (a : ℝ) := by
  simp [Q3.toReal, Q3.ofInt]

theorem Q3.toReal_add (x y : Q3) :
    (x + y).toReal = x.toReal + y.toReal := by
  change (Q3.add x y).toReal = x.toReal + y.toReal
  simp only [Q3.toReal, Q3.add]
  push_cast
  ring

theorem Q3.toReal_sub (x y : Q3) :
    (x - y).toReal = x.toReal - y.toReal := by
  change (Q3.sub x y).toReal = x.toReal - y.toReal
  simp only [Q3.toReal, Q3.sub]
  push_cast
  ring

theorem Q3.toReal_neg (x : Q3) :
    (-x).toReal = -x.toReal := by
  change (Q3.neg x).toReal = -x.toReal
  simp only [Q3.toReal, Q3.neg]
  push_cast
  ring

theorem Q3.toReal_scale (x : Q3) (k : Int) :
    (x.scale k).toReal = (k : ℝ) * x.toReal := by
  simp only [Q3.toReal, Q3.scale]
  push_cast
  ring

theorem Q3.toReal_productNumerator (x y : Q3) :
    (Q3.productNumerator x y).toReal = 2 * x.toReal * y.toReal := by
  have hsqrt : (√3 : ℝ) ^ 2 = 3 :=
    Real.sq_sqrt (by norm_num)
  simp only [Q3.toReal, Q3.productNumerator]
  push_cast
  field_simp
  grind

theorem Q3.sqrt3_irrational : Irrational (√3 : ℝ) := by
  exact Nat.prime_three.irrational_sqrt

theorem Q3.toReal_injective : Function.Injective Q3.toReal := by
  intro x y h
  have hlinear :
      ((x.a - y.a : Int) : ℝ) +
          ((x.b - y.b : Int) : ℝ) * √3 = 0 := by
    simp only [Q3.toReal] at h
    push_cast
    linarith
  by_cases hb : x.b = y.b
  · have ha : x.a = y.a := by
      have hzero : ((x.a - y.a : Int) : ℝ) = 0 := by
        simpa [hb] using hlinear
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp hzero)
    cases x
    cases y
    simp_all
  · have hbd : ((x.b - y.b : Int) : ℝ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr hb
    have hratio :
        (√3 : ℝ) =
          (((-(x.a - y.a)) : Int) : ℝ) / ((x.b - y.b : Int) : ℝ) := by
      apply (eq_div_iff hbd).2
      push_cast at hlinear ⊢
      linarith only [hlinear]
    exact False.elim
      ((Q3.sqrt3_irrational.ne_rational (-(x.a - y.a)) (x.b - y.b)) hratio)

end TessellaProofs
