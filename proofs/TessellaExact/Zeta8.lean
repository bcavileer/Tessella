module

public import TessellaExact.FloatOf

/-!
# Exact eighth-root coefficients `ℤ[ζ₈]` and Ammann–Beenker tiles

Elements use coefficients of `1, ζ₈, ζ₈², ζ₈³`; multiplication reduces modulo
`Φ₈(X) = X⁴ + 1` (`ζ₈⁴ = -1`). Every vertex of de Bruijn's 4-grid
Ammann–Beenker tiling is an exact element of `ℤ[ζ₈]`.
-/

public section

namespace TessellaExact

/-- A normal-form coefficient vector for an element of `ℤ[ζ₈]`. -/
structure Zeta8 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr, Inhabited, Ord

instance : BEq Zeta8 where
  beq x y := x.c0 == y.c0 && x.c1 == y.c1 &&
    x.c2 == y.c2 && x.c3 == y.c3

theorem Zeta8.beq_iff_eq (a b : Zeta8) : (a == b) = true ↔ a = b := by
  change (a.c0 == b.c0 && a.c1 == b.c1 &&
    a.c2 == b.c2 && a.c3 == b.c3) = true ↔ a = b
  cases a; cases b
  simp only [Bool.and_eq_true, _root_.beq_iff_eq, Zeta8.mk.injEq]
  exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ⟨h0, h1, h2, h3⟩,
    fun ⟨h0, h1, h2, h3⟩ => ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩⟩

instance : LawfulBEq Zeta8 where
  rfl {a} := (Zeta8.beq_iff_eq a a).mpr rfl
  eq_of_beq {a b} h := (Zeta8.beq_iff_eq a b).mp h

namespace Zeta8

@[expose, inline] def zero : Zeta8 := ⟨0, 0, 0, 0⟩
@[expose, inline] def one : Zeta8 := ⟨1, 0, 0, 0⟩
@[expose, inline] def zeta : Zeta8 := ⟨0, 1, 0, 0⟩

@[expose, inline] def add (x y : Zeta8) : Zeta8 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

@[expose, inline] def sub (x y : Zeta8) : Zeta8 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

@[expose, inline] def neg (x : Zeta8) : Zeta8 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

@[expose, inline] def scale (x : Zeta8) (k : Int) : Zeta8 :=
  ⟨k * x.c0, k * x.c1, k * x.c2, k * x.c3⟩

@[expose, inline] def ofInt (k : Int) : Zeta8 := ⟨k, 0, 0, 0⟩
@[expose, inline] def nsmul (n : Nat) (x : Zeta8) : Zeta8 := scale x (Int.ofNat n)
@[expose, inline] def zsmul (n : Int) (x : Zeta8) : Zeta8 := scale x n

/-- Multiply in `ℤ[ζ₈]`, reducing `ζ₈⁴ = -1, ζ₈⁵ = -ζ₈, ζ₈⁶ = -ζ₈²`. -/
@[expose, inline] def mul (x y : Zeta8) : Zeta8 :=
  let p0 := x.c0 * y.c0
  let p1 := x.c0 * y.c1 + x.c1 * y.c0
  let p2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let p3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let p4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let p5 := x.c2 * y.c3 + x.c3 * y.c2
  let p6 := x.c3 * y.c3
  ⟨p0 - p4, p1 - p5, p2 - p6, p3⟩

@[expose] def pow (x : Zeta8) : Nat → Zeta8
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Neg Zeta8 := ⟨neg⟩
instance : Add Zeta8 := ⟨add⟩
instance : Sub Zeta8 := ⟨sub⟩
instance : Mul Zeta8 := ⟨mul⟩
instance : Pow Zeta8 Nat := ⟨pow⟩

theorem zeta_pow_eight : pow zeta 8 = one := rfl
theorem zeta_cyclotomic : add (pow zeta 4) one = zero := rfl

/-- Exact 45° rotation (`x ↦ ζ₈ * x`): one negation, zero multiplications. -/
@[expose, inline] def rotateStep (x : Zeta8) : Zeta8 :=
  ⟨-x.c3, x.c0, x.c1, x.c2⟩

theorem rotateStep_eq_mul (x : Zeta8) : rotateStep x = mul zeta x := by
  simp only [rotateStep, mul, zeta]
  congr 1 <;> simp

@[expose] def rotate : Nat → Zeta8 → Zeta8
  | 0, x => x
  | k + 1, x => rotateStep (rotate k x)

/-- Exact Ammann–Beenker dual tile for grid directions `k < l < 4`. -/
@[expose] def ammannTile (base : Zeta8) (k l : Nat) : Array Zeta8 :=
  let ek := pow zeta k
  let el := pow zeta l
  #[base, base + ek, base + ek + el, base + el]

@[noinline] def invSqrtTwo : Float :=
  floatOfNat 1 / Float.sqrt (floatOfNat 2)

@[inline] def toFloatRe (x : Zeta8) : Float :=
  floatOfInt x.c0 + (floatOfInt x.c1 - floatOfInt x.c3) * invSqrtTwo

@[inline] def toFloatIm (x : Zeta8) : Float :=
  floatOfInt x.c2 + (floatOfInt x.c1 + floatOfInt x.c3) * invSqrtTwo

end Zeta8

end TessellaExact
