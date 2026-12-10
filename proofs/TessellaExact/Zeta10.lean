module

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
  deriving DecidableEq, Repr, Inhabited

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

/-- Floating conversion is only the host boundary, not part of exact equality. -/
@[inline] def toFloatRe (x : Zeta10) : Float :=
  let pi := 3.141592653589793
  let z1 : Float := Float.cos (pi / 5.0)
  let z2 : Float := Float.cos (2.0 * pi / 5.0)
  let z3 : Float := Float.cos (3.0 * pi / 5.0)
  Float.ofInt x.c0 + Float.ofInt x.c1 * z1 +
    Float.ofInt x.c2 * z2 + Float.ofInt x.c3 * z3

/-- Convert the imaginary part to a host Float at the execution boundary. -/
@[inline] def toFloatIm (x : Zeta10) : Float :=
  let pi := 3.141592653589793
  let ζ := Float.sin (pi / 5.0)
  Float.ofInt x.c1 * ζ + Float.ofInt x.c2 * Float.sin (2.0 * pi / 5.0) +
    Float.ofInt x.c3 * Float.sin (3.0 * pi / 5.0)

end Zeta10

end TessellaExact
