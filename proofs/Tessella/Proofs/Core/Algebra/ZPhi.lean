module

public import Tessella.Exact.Algebra.ZPhi
public import Tessella.Proofs.Core.Algebra.QuadraticInt
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Real embeddings and sign correctness for {lit}`ℤ[φ]`

Proves ring homomorphism, injectivity, Galois conjugation, weighted trace,
norm identity, and exact positivity checking for {name}`Tessella.Exact.ZPhi`.
-/

public section

namespace Tessella.Exact.ZPhi

@[ext] theorem ext {x y : ZPhi} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

@[expose] noncomputable def golden : ℝ := (1 + √5) / 2

theorem golden_sq : golden ^ 2 = golden + 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold golden
  nlinarith

@[expose] noncomputable def toReal (x : ZPhi) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * golden

@[simp] theorem toReal_zero : toReal zero = 0 := by simp [toReal, zero]
@[simp] theorem toReal_one : toReal one = 1 := by simp [toReal, one]
@[simp] theorem toReal_phi : toReal phi = golden := by simp [toReal, phi]
@[simp] theorem toReal_ofInt (n : Int) : toReal (ofInt n) = n := by simp [toReal, ofInt]

@[simp] theorem toReal_add (x y : ZPhi) :
    toReal (add x y) = toReal x + toReal y := by
  cases x; cases y
  simp only [toReal, add, Int.cast_add]
  ring

@[simp] theorem toReal_neg (x : ZPhi) : toReal (neg x) = -toReal x := by
  cases x
  simp only [toReal, neg, Int.cast_neg]
  ring

@[simp] theorem toReal_sub (x y : ZPhi) :
    toReal (sub x y) = toReal x - toReal y := by
  simp only [sub, toReal_add, toReal_neg, sub_eq_add_neg]

@[simp] theorem toReal_mul (x y : ZPhi) :
    toReal (mul x y) = toReal x * toReal y := by
  cases x with | mk xa xb =>
    cases y with | mk ya yb =>
      simp only [toReal, mul, Int.cast_add, Int.cast_mul]
      linear_combination -(xb : ℝ) * (yb : ℝ) * golden_sq

theorem toReal_injective : Function.Injective toReal := by
  intro x y h
  have h' : QuadraticInt.toReal (⟨2*x.a+x.b, x.b⟩ : QuadraticInt 5) =
      QuadraticInt.toReal (⟨2*y.a+y.b, y.b⟩ : QuadraticInt 5) := by
    simp only [QuadraticInt.toReal, toReal, golden] at *
    push_cast
    linarith
  have hi := QuadraticInt.toReal_injective_of_irrational
    (by simpa using (show Nat.Prime 5 by decide).irrational_sqrt) h'
  have hb := congrArg QuadraticInt.b hi
  have ha := congrArg QuadraticInt.a hi
  simp only at ha hb
  apply ext <;> omega

@[simp] theorem toReal_conj (x : ZPhi) :
    toReal (conj x) = (x.a : ℝ) + (x.b : ℝ) * (1 - golden) := by
  cases x
  simp only [toReal, conj, Int.cast_add, Int.cast_neg]
  ring

@[expose] noncomputable def toConjugateReal (x : ZPhi) : ℝ := toReal (conj x)

theorem toConjugateReal_add (x y : ZPhi) :
    toConjugateReal (add x y) = toConjugateReal x + toConjugateReal y := by
  cases x; cases y
  simp only [toConjugateReal, toReal_conj, add, Int.cast_add]
  ring

theorem toConjugateReal_sub (x y : ZPhi) :
    toConjugateReal (sub x y) = toConjugateReal x - toConjugateReal y := by
  cases x; cases y
  simp only [toConjugateReal, toReal_conj, sub, add, neg, Int.cast_add, Int.cast_neg]
  ring

theorem toConjugateReal_mul (x y : ZPhi) :
    toConjugateReal (mul x y) = toConjugateReal x * toConjugateReal y := by
  cases x with | mk xa xb =>
    cases y with | mk ya yb =>
      simp only [toConjugateReal, toReal_conj, mul, Int.cast_add, Int.cast_mul]
      linear_combination -(xb : ℝ) * (yb : ℝ) * golden_sq

theorem toConjugateReal_add' (x y : ZPhi) :
    toConjugateReal (x + y) = toConjugateReal x + toConjugateReal y :=
  toConjugateReal_add x y

theorem toConjugateReal_mul' (x y : ZPhi) :
    toConjugateReal (x * y) = toConjugateReal x * toConjugateReal y :=
  toConjugateReal_mul x y

/-- The E8 weights extract twice the constant coefficient, not the field trace. -/
theorem weighted_trace (x : ZPhi) :
    (1 - 1 / √5) * toReal x + (1 + 1 / √5) * toConjugateReal x = 2 * (x.a : ℝ) := by
  have hn : (√5 : ℝ) ≠ 0 := by positivity
  cases x with | mk a b =>
    simp only [toConjugateReal, toReal, conj, golden, Int.cast_add, Int.cast_neg]
    field_simp
    ring

theorem toReal_add' (x y : ZPhi) : toReal (x + y) = toReal x + toReal y :=
  toReal_add x y

theorem toReal_sub' (x y : ZPhi) : toReal (x - y) = toReal x - toReal y :=
  toReal_sub x y

theorem toReal_mul' (x y : ZPhi) : toReal (x * y) = toReal x * toReal y :=
  toReal_mul x y

theorem toReal_neg' (x : ZPhi) : toReal (-x) = -toReal x :=
  toReal_neg x

theorem toReal_zero' : toReal (0 : ZPhi) = 0 := toReal_zero

theorem add_a (x y : ZPhi) : (x + y).a = x.a + y.a := rfl
theorem add_b (x y : ZPhi) : (x + y).b = x.b + y.b := rfl
theorem sub_a (x y : ZPhi) : (x - y).a = x.a + -y.a := rfl
theorem sub_b (x y : ZPhi) : (x - y).b = x.b + -y.b := rfl
theorem mul_a (x y : ZPhi) : (x * y).a = x.a * y.a + x.b * y.b := rfl
theorem mul_b (x y : ZPhi) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

end Tessella.Exact.ZPhi


namespace Tessella.Exact.ZPhi

theorem golden_eq_realGoldenRatio : golden = Real.goldenRatio := by
  rfl

theorem toReal_conj_eq_goldenConj (x : ZPhi) :
    toConjugateReal x = (x.a : ℝ) + (x.b : ℝ) * Real.goldenConj := by
  rw [toConjugateReal, toReal_conj, golden_eq_realGoldenRatio, ← Real.one_sub_goldenConj]

theorem norm_identity (x : ZPhi) :
    toReal x * toConjugateReal x = (normInteger x : ℝ) := by
  rw [toReal, toReal_conj_eq_goldenConj, golden_eq_realGoldenRatio, normInteger]
  rw [← Real.one_sub_goldenConj]
  push_cast
  nlinarith [Real.goldenRatio_sq]

theorem isPositive_correct (x : ZPhi) : isPositive x = true ↔ 0 < toReal x := by
  have hψ : Real.goldenConj < 0 := by
    rw [← Real.one_sub_goldenConj]
    linarith [Real.one_lt_goldenRatio]
  by_cases hb0 : x.b = 0
  · simp [isPositive, hb0, toReal]
  · by_cases hbPos : 0 < x.b
    · by_cases haNonneg : 0 ≤ x.a
      · have hReal : 0 < toReal x := by
          rw [toReal, golden_eq_realGoldenRatio]
          have ha : 0 ≤ (x.a : ℝ) := by exact_mod_cast haNonneg
          have hb : 0 < (x.b : ℝ) := by exact_mod_cast hbPos
          positivity
        simpa [isPositive, hb0, hbPos, haNonneg] using hReal
      · have haNeg : x.a < 0 := lt_of_not_ge haNonneg
        have hConj : toConjugateReal x < 0 := by
          rw [toReal_conj_eq_goldenConj]
          have ha : (x.a : ℝ) < 0 := by exact_mod_cast haNeg
          have hb : 0 < (x.b : ℝ) := by exact_mod_cast hbPos
          exact add_neg_of_neg_of_nonpos ha (le_of_lt (mul_neg_of_pos_of_neg hb hψ))
        have hNormSign : 0 < toReal x ↔ (normInteger x : ℝ) < 0 := by
          rw [← norm_identity]
          constructor
          · intro h; exact mul_neg_of_pos_of_neg h hConj
          · intro h
            rcases mul_neg_iff.mp h with ⟨hpos, _⟩ | ⟨_, hConjPos⟩
            · exact hpos
            · exact (not_lt_of_ge (le_of_lt hConj) hConjPos).elim
        have hCast : normInteger x < 0 ↔ (normInteger x : ℝ) < 0 := by norm_cast
        simpa [isPositive, hb0, hbPos, haNonneg] using hCast.trans hNormSign.symm
    · have hbNeg : x.b < 0 := by omega
      by_cases haNonpos : x.a ≤ 0
      · have hNotReal : ¬ 0 < toReal x := by
          rw [toReal, golden_eq_realGoldenRatio]
          have ha : (x.a : ℝ) ≤ 0 := by exact_mod_cast haNonpos
          have hb : (x.b : ℝ) < 0 := by exact_mod_cast hbNeg
          have hterm : (x.b : ℝ) * Real.goldenRatio < 0 :=
            mul_neg_of_neg_of_pos hb Real.goldenRatio_pos
          linarith
        simpa [isPositive, hb0, hbPos, haNonpos] using hNotReal
      · have haPos : 0 < x.a := lt_of_not_ge haNonpos
        have hConj : 0 < toConjugateReal x := by
          rw [toReal_conj_eq_goldenConj]
          have ha : 0 < (x.a : ℝ) := by exact_mod_cast haPos
          have hb : (x.b : ℝ) < 0 := by exact_mod_cast hbNeg
          exact add_pos_of_pos_of_nonneg ha (le_of_lt (mul_pos_of_neg_of_neg hb hψ))
        have hNormSign : 0 < toReal x ↔ 0 < (normInteger x : ℝ) := by
          rw [← norm_identity]
          constructor
          · intro h; exact mul_pos h hConj
          · intro h
            rcases mul_pos_iff.mp h with ⟨hpos, _⟩ | ⟨_, hbad⟩
            · exact hpos
            · exact (not_lt_of_ge (le_of_lt hConj) hbad).elim
        have hCast : 0 < normInteger x ↔ 0 < (normInteger x : ℝ) := by norm_cast
        simpa [isPositive, hb0, hbPos, haNonpos] using hCast.trans hNormSign.symm

end Tessella.Exact.ZPhi
