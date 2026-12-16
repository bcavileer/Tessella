module

public import Tessella.Exact.Algebra.QuadraticInt
public import Tessella.Exact.Tilings.Periodic.Lattice
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real and Complex interpretation of {lit}`QuadraticInt d` ({lit}`ℤ[√d]`)

Connects the Mathlib-free executable ring {lit}`Tessella.Exact.QuadraticInt d` to {lit}`ℝ`
and {lit}`ℂ`. For {lit}`d = 2` and {lit}`d = 3`, irrationality of {lit}`√d` yields injectivity of
{lit}`toReal`, from which {name}`CommRing` is pulled back cleanly via
{name}`Function.Injective.commRing`.
-/

public section

namespace Tessella.Exact.QuadraticInt

@[ext] theorem ext {d : Int} {x y : QuadraticInt d}
    (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

instance {d : Int} : Zero (QuadraticInt d) := ⟨zero⟩
instance {d : Int} : One (QuadraticInt d) := ⟨one⟩
instance {d : Int} : SMul ℕ (QuadraticInt d) := ⟨nsmul⟩
instance {d : Int} : SMul ℤ (QuadraticInt d) := ⟨zsmul⟩
instance {d : Int} : NatCast (QuadraticInt d) := ⟨fun n => ofInt (Int.ofNat n)⟩
instance {d : Int} : IntCast (QuadraticInt d) := ⟨ofInt⟩

/-- Interpret `a + b√d` in {lean}`ℝ`. -/
@[expose] noncomputable def toReal {d : Int} (x : QuadraticInt d) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * √(d : ℝ)

@[simp] theorem toReal_zero {d : Int} : toReal (zero : QuadraticInt d) = 0 := by
  simp [toReal, zero]

@[simp] theorem toReal_one {d : Int} : toReal (one : QuadraticInt d) = 1 := by
  simp [toReal, one]

@[simp] theorem toReal_ofInt {d : Int} (k : Int) :
    toReal (ofInt k : QuadraticInt d) = (k : ℝ) := by
  simp [toReal, ofInt]

@[simp] theorem toReal_add {d : Int} (x y : QuadraticInt d) :
    toReal (add x y) = toReal x + toReal y := by
  cases x; cases y; simp [toReal, add]; ring

@[simp] theorem toReal_sub {d : Int} (x y : QuadraticInt d) :
    toReal (sub x y) = toReal x - toReal y := by
  cases x; cases y; simp [toReal, sub]; ring

@[simp] theorem toReal_neg {d : Int} (x : QuadraticInt d) :
    toReal (neg x) = -toReal x := by
  cases x; simp [toReal, neg]; ring

@[simp] theorem toReal_scale {d : Int} (x : QuadraticInt d) (k : Int) :
    toReal (scale x k) = (k : ℝ) * toReal x := by
  cases x; simp [toReal, scale]; ring

@[simp] theorem toReal_mul {d : Int} (hd : 0 ≤ d) (x y : QuadraticInt d) :
    toReal (mul x y) = toReal x * toReal y := by
  have hd' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsq : (√(d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hd'
  cases x with
  | mk xa xb =>
    cases y with
    | mk ya yb =>
      simp only [toReal, mul]
      push_cast
      calc
        (xa : ℝ) * ya + d * xb * yb + (xa * yb + xb * ya) * √(d : ℝ)
            = xa * ya + xb * yb * (√(d : ℝ)) ^ 2 + (xa * yb + xb * ya) * √(d : ℝ) := by
                rw [hsq]; ring
        _ = (xa + xb * √(d : ℝ)) * (ya + yb * √(d : ℝ)) := by ring

@[simp] theorem toReal_pow {d : Int} (hd : 0 ≤ d) (x : QuadraticInt d) (n : Nat) :
    toReal (pow x n) = toReal x ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow, toReal_mul hd, ih, pow_succ]

theorem toReal_injective_of_irrational {d : Int} (hirr : Irrational √(d : ℝ)) :
    Function.Injective (toReal : QuadraticInt d → ℝ) := by
  intro x y h
  have hlin : ((x.a - y.a : Int) : ℝ) + ((x.b - y.b : Int) : ℝ) * √(d : ℝ) = 0 := by
    simp only [toReal] at h
    push_cast
    linarith
  by_cases hb : x.b = y.b
  · have ha : x.a = y.a := by
      have hz : ((x.a - y.a : Int) : ℝ) = 0 := by simpa [hb] using hlin
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp hz)
    ext <;> assumption
  · have hbd : ((x.b - y.b : Int) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hb
    have hrat : √(d : ℝ) = (((-(x.a - y.a)) : Int) : ℝ) / ((x.b - y.b : Int) : ℝ) := by
      apply (eq_div_iff hbd).2
      push_cast at hlin ⊢
      linarith only [hlin]
    exact False.elim (hirr.ne_rational (-(x.a - y.a)) (x.b - y.b) hrat)

theorem toReal_injective_two : Function.Injective (toReal : QuadraticInt 2 → ℝ) :=
  toReal_injective_of_irrational (by simpa using Nat.prime_two.irrational_sqrt)

theorem toReal_injective_three : Function.Injective (toReal : QuadraticInt 3 → ℝ) :=
  toReal_injective_of_irrational (by simpa using Nat.prime_three.irrational_sqrt)

noncomputable instance : CommRing (QuadraticInt 2) :=
  toReal_injective_two.commRing toReal
    toReal_zero toReal_one toReal_add (toReal_mul (by norm_num))
    toReal_neg toReal_sub
    (fun n x => by change toReal (nsmul n x) = n • toReal x; simp [nsmul])
    (fun n x => by change toReal (zsmul n x) = n • toReal x; simp [zsmul])
    (toReal_pow (by norm_num))
    (fun n => by change toReal (ofInt (Int.ofNat n)) = (n : ℝ); simp)
    toReal_ofInt

noncomputable instance : CommRing (QuadraticInt 3) :=
  toReal_injective_three.commRing toReal
    toReal_zero toReal_one toReal_add (toReal_mul (by norm_num))
    toReal_neg toReal_sub
    (fun n x => by change toReal (nsmul n x) = n • toReal x; simp [nsmul])
    (fun n x => by change toReal (zsmul n x) = n • toReal x; simp [zsmul])
    (toReal_pow (by norm_num))
    (fun n => by change toReal (ofInt (Int.ofNat n)) = (n : ℝ); simp)
    toReal_ofInt

/-- Ring homomorphism {lit}`ℤ[√2] →+* ℝ`. -/
@[expose] noncomputable def toRealHom2 : QuadraticInt 2 →+* ℝ where
  toFun := toReal
  map_zero' := toReal_zero
  map_one' := toReal_one
  map_add' := toReal_add
  map_mul' := toReal_mul (by norm_num)

/-- Ring homomorphism {lit}`ℤ[√3] →+* ℝ`. -/
@[expose] noncomputable def toRealHom3 : QuadraticInt 3 →+* ℝ where
  toFun := toReal
  map_zero' := toReal_zero
  map_one' := toReal_one
  map_add' := toReal_add
  map_mul' := toReal_mul (by norm_num)

end Tessella.Exact.QuadraticInt

namespace Tessella.Exact.PointQ

/-- Embed a {lean}`PointQ d` into {lean}`ℂ` (with optional real scale factor, e.g. {lean}`1/2`
for half-integer lattices). -/
@[expose] noncomputable def toComplex {d : Int} (scale : ℝ) (p : PointQ d) : ℂ :=
  ⟨scale * p.x.toReal, scale * p.y.toReal⟩

theorem toComplex_add {d : Int} (scale : ℝ) (p q : PointQ d) :
    toComplex scale (p + q) = toComplex scale p + toComplex scale q := by
  have hx : (p + q).x.toReal = p.x.toReal + q.x.toReal := QuadraticInt.toReal_add p.x q.x
  have hy : (p + q).y.toReal = p.y.toReal + q.y.toReal := QuadraticInt.toReal_add p.y q.y
  apply Complex.ext <;> simp [toComplex, hx, hy] <;> ring

theorem toComplex_sub {d : Int} (scale : ℝ) (p q : PointQ d) :
    toComplex scale (p - q) = toComplex scale p - toComplex scale q := by
  have hx : (p - q).x.toReal = p.x.toReal - q.x.toReal := QuadraticInt.toReal_sub p.x q.x
  have hy : (p - q).y.toReal = p.y.toReal - q.y.toReal := QuadraticInt.toReal_sub p.y q.y
  apply Complex.ext <;> simp [toComplex, hx, hy] <;> ring

theorem dot_toComplex {d : Int} (hd : 0 ≤ d) (scale : ℝ) (p q : PointQ d) :
    (toComplex scale p).re * (toComplex scale q).re +
      (toComplex scale p).im * (toComplex scale q).im =
      scale ^ 2 * (p.dot q).toReal := by
  have hdot : (p.dot q).toReal = p.x.toReal * q.x.toReal + p.y.toReal * q.y.toReal := by
    change (QuadraticInt.add (QuadraticInt.mul p.x q.x) (QuadraticInt.mul p.y q.y)).toReal = _
    rw [QuadraticInt.toReal_add, QuadraticInt.toReal_mul hd, QuadraticInt.toReal_mul hd]
  simp only [toComplex, hdot]
  ring

theorem normSq_toComplex_sub {d : Int} (hd : 0 ≤ d) (scale : ℝ) (p q : PointQ d) :
    Complex.normSq (toComplex scale p - toComplex scale q) =
      scale ^ 2 * ((p - q).squaredLength.toReal) := by
  rw [← toComplex_sub, Complex.normSq_apply]
  exact dot_toComplex hd scale (p - q) (p - q)

end Tessella.Exact.PointQ

namespace Tessella.Exact.PeriodicSpec

/-- Regularity in {lit}`ℤ[√d]` implies exact Euclidean edge lengths and interior
dot products for the embedded polygon in {lean}`ℂ` at any scale {name}`scale`. -/
theorem tileIsRegular_toComplex {d : Int} (hd : 0 ≤ d) (spec : PeriodicSpec d)
    (tile : PeriodicTile d) (scale : ℝ)
    (hreg : spec.tileIsRegular tile = true) :
    ∃ expectedDot, spec.expectedInteriorDot tile.sides = some expectedDot ∧
      0 < tile.sides ∧ tile.vertices.size = tile.sides ∧
      ∀ i, i < tile.vertices.size →
        let cur := PointQ.toComplex scale tile.vertices[i]!
        let nxt := PointQ.toComplex scale tile.vertices[(i + 1) % tile.vertices.size]!
        let prv := PointQ.toComplex scale
          tile.vertices[(i + tile.vertices.size - 1) % tile.vertices.size]!
        Complex.normSq (nxt - cur) = scale ^ 2 * spec.edgeLengthSq.toReal ∧
        (prv - cur).re * (nxt - cur).re + (prv - cur).im * (nxt - cur).im =
          scale ^ 2 * expectedDot.toReal := by
  unfold tileIsRegular at hreg
  cases hdot : spec.expectedInteriorDot tile.sides with
  | none => simp [hdot] at hreg
  | some expectedDot =>
      simp only [hdot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        List.all_eq_true, List.mem_range] at hreg
      obtain ⟨⟨hpos, hsize⟩, hall⟩ := hreg
      refine ⟨expectedDot, rfl, hpos, hsize, ?_⟩
      intro i hi
      obtain ⟨hlen, hangle⟩ := hall i hi
      dsimp only
      constructor
      · rw [PointQ.normSq_toComplex_sub hd, hlen]
      · rw [← PointQ.toComplex_sub, ← PointQ.toComplex_sub,
          PointQ.dot_toComplex hd, hangle]

end Tessella.Exact.PeriodicSpec
