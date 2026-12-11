module

public import TessellaExact.FloatOf

/-!
# Exact tenth-root coefficients

The field represented here is the degree-four ring `ℤ[ζ₁₀]`. Elements use
coefficients of `1, ζ, ζ², ζ³`; multiplication reduces modulo
`Φ₁₀(X) = X⁴ - X³ + X² - X + 1`.
-/

public section

namespace TessellaExact

/-- A normal-form coefficient vector for an element of `ℤ[ζ₁₀]`. -/
structure Zeta10 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr, Inhabited, Ord

instance : BEq Zeta10 where
  beq x y := x.c0 == y.c0 && x.c1 == y.c1 &&
    x.c2 == y.c2 && x.c3 == y.c3

instance : Hashable Zeta10 where
  hash x := mixHash (mixHash (hash x.c0) (hash x.c1))
    (mixHash (hash x.c2) (hash x.c3))

instance : EquivBEq Zeta10 where
  symm {a b} h := by
    change (a.c0 == b.c0 && a.c1 == b.c1 &&
      a.c2 == b.c2 && a.c3 == b.c3) = true at h
    change (b.c0 == a.c0 && b.c1 == a.c1 &&
      b.c2 == a.c2 && b.c3 == a.c3) = true
    simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
    rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    exact ⟨⟨⟨h0.symm, h1.symm⟩, h2.symm⟩, h3.symm⟩
  trans {a b c} hab hbc := by
    change (a.c0 == b.c0 && a.c1 == b.c1 &&
      a.c2 == b.c2 && a.c3 == b.c3) = true at hab
    change (b.c0 == c.c0 && b.c1 == c.c1 &&
      b.c2 == c.c2 && b.c3 == c.c3) = true at hbc
    change (a.c0 == c.c0 && a.c1 == c.c1 &&
      a.c2 == c.c2 && a.c3 == c.c3) = true
    simp only [Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
    rcases hab with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    rcases hbc with ⟨⟨⟨k0, k1⟩, k2⟩, k3⟩
    exact ⟨⟨⟨h0.trans k0, h1.trans k1⟩, h2.trans k2⟩, h3.trans k3⟩
  rfl {a} := by
    change (a.c0 == a.c0 && a.c1 == a.c1 &&
      a.c2 == a.c2 && a.c3 == a.c3) = true
    simp

instance : LawfulBEq Zeta10 where
  rfl {a} := by
    change (a.c0 == a.c0 && a.c1 == a.c1 &&
      a.c2 == a.c2 && a.c3 == a.c3) = true
    simp
  eq_of_beq {a b} h := by
    change (a.c0 == b.c0 && a.c1 == b.c1 &&
      a.c2 == b.c2 && a.c3 == b.c3) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    cases a
    cases b
    simp_all

instance : LawfulHashable Zeta10 where
  hash_eq a b h := by
    change (a.c0 == b.c0 && a.c1 == b.c1 &&
      a.c2 == b.c2 && a.c3 == b.c3) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    cases a
    cases b
    simp_all

namespace Zeta10

/-- Zero in the coefficient ring. -/
@[expose, inline] def zero : Zeta10 := ⟨0, 0, 0, 0⟩

/-- One in the coefficient ring. -/
@[expose, inline] def one : Zeta10 := ⟨1, 0, 0, 0⟩

/-- The distinguished generator `ζ₁₀`. -/
@[expose, inline] def zeta : Zeta10 := ⟨0, 1, 0, 0⟩

/-- Add two coefficient vectors. -/
@[expose, inline] def add (x y : Zeta10) : Zeta10 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

/-- Subtract two coefficient vectors. -/
@[expose, inline] def sub (x y : Zeta10) : Zeta10 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

/-- Negate a coefficient vector. -/
@[expose, inline] def neg (x : Zeta10) : Zeta10 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

/-- Multiply by an integer scalar. -/
@[expose, inline] def scale (x : Zeta10) (k : Int) : Zeta10 :=
  ⟨k * x.c0, k * x.c1, k * x.c2, k * x.c3⟩

/-- Embed an integer as a cyclotomic coefficient. -/
@[expose, inline] def ofInt (k : Int) : Zeta10 :=
  ⟨k, 0, 0, 0⟩

/-- Natural scalar multiplication. -/
@[expose, inline] def nsmul (n : Nat) (x : Zeta10) : Zeta10 :=
  scale x (Int.ofNat n)

/-- Integer scalar multiplication. -/
@[expose, inline] def zsmul (n : Int) (x : Zeta10) : Zeta10 :=
  scale x n

/-- Multiply in `ℤ[ζ₁₀]`, reducing `ζ⁴, ζ⁵, ζ⁶` with `Φ₁₀`. -/
@[expose, inline] def mul (x y : Zeta10) : Zeta10 :=
  let p0 := x.c0 * y.c0
  let p1 := x.c0 * y.c1 + x.c1 * y.c0
  let p2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let p3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let p4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let p5 := x.c2 * y.c3 + x.c3 * y.c2
  let p6 := x.c3 * y.c3
  ⟨p0 - p4 - p5, p1 + p4 - p6, p2 - p4, p3 + p4⟩

/-- Repeated cyclotomic multiplication. -/
@[expose] def pow (x : Zeta10) : Nat → Zeta10
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Negate an element using the public arithmetic operation. -/
instance : Neg Zeta10 := ⟨neg⟩

/-- Add elements using normal-form coefficient addition. -/
instance : Add Zeta10 := ⟨add⟩

/-- Subtract elements using normal-form coefficient subtraction. -/
instance : Sub Zeta10 := ⟨sub⟩

/-- Multiply elements in the cyclotomic quotient ring. -/
instance : Mul Zeta10 := ⟨mul⟩

/-- Raise an element to a natural power. -/
instance : HPow Zeta10 Nat Zeta10 := ⟨pow⟩

/-- The generator satisfies the tenth root equation exactly. -/
theorem zeta_pow_ten : pow zeta 10 = one := by
  rfl

/-- The generator satisfies the degree-four cyclotomic relation exactly. -/
theorem zeta_cyclotomic :
    add (sub (add (sub (pow zeta 4) (pow zeta 3)) (pow zeta 2)) zeta) one = zero := by
  rfl

/-- Multiply by `ζ₁₀`, a rotation by 36°. Written out on coefficients so it
costs four additions and no multiplications. -/
@[expose, inline] def rotateStep (x : Zeta10) : Zeta10 :=
  ⟨-x.c3, x.c0 + x.c3, x.c1 - x.c3, x.c2 + x.c3⟩

theorem rotateStep_eq_mul (x : Zeta10) : rotateStep x = mul zeta x := by
  simp only [rotateStep, mul, zeta]
  congr 1 <;> simp

/-- Multiply by `ζ₁₀ ^ k`: rotate by `k` steps of 36°. -/
@[expose] def rotate : Nat → Zeta10 → Zeta10
  | 0, x => x
  | k + 1, x => rotateStep (rotate k x)

theorem rotateStep_injective {x y : Zeta10} (h : rotateStep x = rotateStep y) :
    x = y := by
  cases x
  cases y
  simp only [rotateStep, Zeta10.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [Zeta10.mk.injEq]
  omega

theorem rotate_injective (k : Nat) {x y : Zeta10} (h : rotate k x = rotate k y) :
    x = y := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (rotateStep_injective h)

/-- The small trigonometric constants used only at the Float boundary. -/
@[noinline] def cosPiOverFive : Float :=
  Float.cos (3.141592653589793 / 5.0)

@[noinline] def cosTwoPiOverFive : Float :=
  Float.cos (2.0 * 3.141592653589793 / 5.0)

@[noinline] def cosThreePiOverFive : Float :=
  Float.cos (3.0 * 3.141592653589793 / 5.0)

@[noinline] def sinPiOverFive : Float :=
  Float.sin (3.141592653589793 / 5.0)

@[noinline] def sinTwoPiOverFive : Float :=
  Float.sin (2.0 * 3.141592653589793 / 5.0)

@[noinline] def sinThreePiOverFive : Float :=
  Float.sin (3.0 * 3.141592653589793 / 5.0)

/-- Floating conversion is only the host boundary, not part of exact equality. -/
@[inline] def toFloatRe (x : Zeta10) : Float :=
  floatOfInt x.c0 + floatOfInt x.c1 * cosPiOverFive +
    floatOfInt x.c2 * cosTwoPiOverFive +
    floatOfInt x.c3 * cosThreePiOverFive

/-- Convert the imaginary part to a host Float at the execution boundary. -/
@[inline] def toFloatIm (x : Zeta10) : Float :=
  floatOfInt x.c1 * sinPiOverFive +
    floatOfInt x.c2 * sinTwoPiOverFive +
    floatOfInt x.c3 * sinThreePiOverFive

end Zeta10

end TessellaExact
