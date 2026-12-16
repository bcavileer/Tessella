module

/-!
# Exact golden-ratio integers {lit}`ℤ[φ]`

Executable integer arithmetic for elements {lit}`a + b * φ` where {lit}`φ^2 = φ + 1`.
-/

@[expose] public section

namespace Tessella.Exact

/-- An element {lit}`a + b * φ` of {lit}`ℤ[φ]` with `φ² = φ + 1`. -/
structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr, Inhabited

instance : BEq ZPhi := ⟨fun x y => x.a == y.a && x.b == y.b⟩

theorem ZPhi.beq_iff_eq (x y : ZPhi) : (x == y) = true ↔ x = y := by
  change (x.a == y.a && x.b == y.b) = true ↔ x = y
  cases x; cases y
  simp only [Bool.and_eq_true, _root_.beq_iff_eq, ZPhi.mk.injEq]

instance : LawfulBEq ZPhi where
  rfl := (ZPhi.beq_iff_eq _ _).mpr rfl
  eq_of_beq h := (ZPhi.beq_iff_eq _ _).mp h

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one : ZPhi := ⟨1, 0⟩
def phi : ZPhi := ⟨0, 1⟩
def ofInt (n : Int) : ZPhi := ⟨n, 0⟩
def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def sub (x y : ZPhi) : ZPhi := add x (neg y)
def mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def conj (x : ZPhi) : ZPhi := ⟨x.a + x.b, -x.b⟩
def pow (x : ZPhi) : Nat → ZPhi
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Algebraic norm `N(a + b φ) = (a + b φ)(a + b ψ) = a² + ab - b²`. -/
def normInteger (x : ZPhi) : Int :=
  x.a * x.a + x.a * x.b - x.b * x.b

/-- Exact sign predicate for {lit}`a + b φ > 0`. -/
def isPositive (x : ZPhi) : Bool :=
  if x.b = 0 then decide (0 < x.a)
  else if 0 < x.b then
    if 0 ≤ x.a then true else decide (normInteger x < 0)
  else if x.a ≤ 0 then false else decide (0 < normInteger x)

instance : Zero ZPhi := ⟨zero⟩
instance : One ZPhi := ⟨one⟩
instance : Add ZPhi := ⟨add⟩
instance : Neg ZPhi := ⟨neg⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Mul ZPhi := ⟨mul⟩
instance : Pow ZPhi Nat := ⟨pow⟩

theorem phi_squared : phi * phi = phi + one := rfl
theorem phi_inverse : phi * (phi - one) = one := rfl

end ZPhi

end Tessella.Exact
