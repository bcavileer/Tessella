module

public import TessellaExact.FloatOf

/-!
# Exact quadratic integers `ℤ[√d]`

Mathlib-free executable representation of elements `a + b * √d` for an integer
radicand `d`. Unlike a half-integer encoding, `QuadraticInt d` is closed under
multiplication, forming a genuine commutative ring (proved in
`TessellaComplex.QuadraticInt` for `d = 2, 3`). Callers that use half-integer
coordinates (such as 3.4.6.4 over `ℤ[√3]`) store doubled coordinates in
`QuadraticInt 3` and divide by 2 once at the Float boundary.
-/

public section

namespace TessellaExact

/-- An element `a + b * √d` of `ℤ[√d]`. -/
structure QuadraticInt (d : Int) where
  a : Int
  b : Int
  deriving DecidableEq, Repr, Inhabited

namespace QuadraticInt

variable {d : Int}

@[expose, inline] protected def beq (x y : QuadraticInt d) : Bool :=
  x.a == y.a && x.b == y.b

instance : BEq (QuadraticInt d) := ⟨QuadraticInt.beq⟩

theorem beq_iff_eq (x y : QuadraticInt d) : (x == y) = true ↔ x = y := by
  change (x.a == y.a && x.b == y.b) = true ↔ x = y
  cases x; cases y
  simp only [Bool.and_eq_true, _root_.beq_iff_eq, QuadraticInt.mk.injEq]

instance : LawfulBEq (QuadraticInt d) where
  rfl {a} := (beq_iff_eq a a).mpr rfl
  eq_of_beq {a b} h := (beq_iff_eq a b).mp h

@[expose, inline] def zero : QuadraticInt d := ⟨0, 0⟩
@[expose, inline] def one : QuadraticInt d := ⟨1, 0⟩
@[expose, inline] def ofInt (k : Int) : QuadraticInt d := ⟨k, 0⟩

@[expose, inline] def add (x y : QuadraticInt d) : QuadraticInt d :=
  ⟨x.a + y.a, x.b + y.b⟩

@[expose, inline] def sub (x y : QuadraticInt d) : QuadraticInt d :=
  ⟨x.a - y.a, x.b - y.b⟩

@[expose, inline] def neg (x : QuadraticInt d) : QuadraticInt d :=
  ⟨-x.a, -x.b⟩

@[expose, inline] def scale (x : QuadraticInt d) (k : Int) : QuadraticInt d :=
  ⟨k * x.a, k * x.b⟩

@[expose, inline] def nsmul (n : Nat) (x : QuadraticInt d) : QuadraticInt d :=
  scale x (Int.ofNat n)

@[expose, inline] def zsmul (n : Int) (x : QuadraticInt d) : QuadraticInt d :=
  scale x n

@[expose, inline] def mul (x y : QuadraticInt d) : QuadraticInt d :=
  ⟨x.a * y.a + d * x.b * y.b, x.a * y.b + x.b * y.a⟩

@[expose] def pow (x : QuadraticInt d) : Nat → QuadraticInt d
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Add (QuadraticInt d) := ⟨add⟩
instance : Sub (QuadraticInt d) := ⟨sub⟩
instance : Neg (QuadraticInt d) := ⟨neg⟩
instance : Mul (QuadraticInt d) := ⟨mul⟩
instance : Pow (QuadraticInt d) Nat := ⟨pow⟩

@[inline] def toFloat (sqrtD : Float) (x : QuadraticInt d) : Float :=
  floatOfInt x.a + sqrtD * floatOfInt x.b

@[inline] def toHalfFloat (sqrtD : Float) (x : QuadraticInt d) : Float :=
  (floatOfInt x.a + sqrtD * floatOfInt x.b) / floatOfNat 2

end QuadraticInt

/-- A 2D point with coordinates in `ℤ[√d]`. -/
structure PointQ (d : Int) where
  x : QuadraticInt d
  y : QuadraticInt d
  deriving DecidableEq, Repr, Inhabited

namespace PointQ

variable {d : Int}

@[expose, inline] protected def beq (p q : PointQ d) : Bool :=
  p.x == q.x && p.y == q.y

instance : BEq (PointQ d) := ⟨PointQ.beq⟩

theorem beq_iff_eq (p q : PointQ d) : (p == q) = true ↔ p = q := by
  change (p.x == q.x && p.y == q.y) = true ↔ p = q
  cases p; cases q
  simp only [Bool.and_eq_true, _root_.beq_iff_eq, PointQ.mk.injEq]

instance : LawfulBEq (PointQ d) where
  rfl {a} := (beq_iff_eq a a).mpr rfl
  eq_of_beq {a b} h := (beq_iff_eq a b).mp h

@[expose, inline] def zero : PointQ d := ⟨QuadraticInt.zero, QuadraticInt.zero⟩

@[expose, inline] def add (p q : PointQ d) : PointQ d :=
  ⟨p.x + q.x, p.y + q.y⟩

@[expose, inline] def sub (p q : PointQ d) : PointQ d :=
  ⟨p.x - q.x, p.y - q.y⟩

@[expose, inline] def neg (p : PointQ d) : PointQ d :=
  ⟨-p.x, -p.y⟩

@[expose, inline] def scale (p : PointQ d) (k : Int) : PointQ d :=
  ⟨p.x.scale k, p.y.scale k⟩

@[expose, inline] def rotateClockwise (p : PointQ d) : PointQ d :=
  ⟨p.y, -p.x⟩

@[expose, inline] def dot (p q : PointQ d) : QuadraticInt d :=
  p.x * q.x + p.y * q.y

@[expose, inline] def squaredLength (p : PointQ d) : QuadraticInt d :=
  dot p p

instance : Add (PointQ d) := ⟨add⟩
instance : Sub (PointQ d) := ⟨sub⟩
instance : Neg (PointQ d) := ⟨neg⟩

theorem add_assoc (p q r : PointQ d) : (p + q) + r = p + (q + r) := by
  cases p; cases q; cases r
  rename_i px py qx qy rx ry
  cases px; cases py; cases qx; cases qy; cases rx; cases ry
  show PointQ.mk ⟨_ + _ + _, _ + _ + _⟩ ⟨_ + _ + _, _ + _ + _⟩ =
    PointQ.mk ⟨_ + (_ + _), _ + (_ + _)⟩ ⟨_ + (_ + _), _ + (_ + _)⟩
  rw [Int.add_assoc, Int.add_assoc, Int.add_assoc, Int.add_assoc]

theorem add_scale (p : PointQ d) (a b : Int) :
    p.scale a + p.scale b = p.scale (a + b) := by
  cases p; rename_i px py; cases px; cases py
  show PointQ.mk ⟨a * _ + b * _, a * _ + b * _⟩ ⟨a * _ + b * _, a * _ + b * _⟩ =
    PointQ.mk ⟨(a + b) * _, (a + b) * _⟩ ⟨(a + b) * _, (a + b) * _⟩
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]

theorem add_comm (p q : PointQ d) : p + q = q + p := by
  rcases p with ⟨⟨pxa, pxb⟩, ⟨pya, pyb⟩⟩
  rcases q with ⟨⟨qxa, qxb⟩, ⟨qya, qyb⟩⟩
  show PointQ.mk ⟨pxa + qxa, pxb + qxb⟩ ⟨pya + qya, pyb + qyb⟩ =
    PointQ.mk ⟨qxa + pxa, qxb + pxb⟩ ⟨qya + pya, qyb + pyb⟩
  rw [Int.add_comm pxa, Int.add_comm pxb, Int.add_comm pya, Int.add_comm pyb]

end PointQ

end TessellaExact
