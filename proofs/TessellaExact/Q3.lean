module

public import TessellaExact.FloatOf

/-!
Exact numbers of the form `(a + b * sqrt 3) / 2`. The denominator is implicit,
so arithmetic stays over `Int`.
-/

public section

namespace TessellaExact

structure Q3 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

instance : Inhabited Q3 where
  default := ⟨0, 0⟩

namespace Q3

@[expose, inline] protected def beq (x y : Q3) : Bool :=
  x.a == y.a && x.b == y.b

instance : BEq Q3 := ⟨Q3.beq⟩

/-! These operations stay exact because the common denominator is always two. -/

@[expose, inline] def ofInt (a : Int) : Q3 :=
  ⟨2 * a, 0⟩

@[expose, inline] def add (x y : Q3) : Q3 :=
  ⟨x.a + y.a, x.b + y.b⟩

@[expose, inline] def sub (x y : Q3) : Q3 :=
  ⟨x.a - y.a, x.b - y.b⟩

@[expose, inline] def neg (x : Q3) : Q3 :=
  ⟨-x.a, -x.b⟩

@[expose, inline] def scale (x : Q3) (k : Int) : Q3 :=
  ⟨k * x.a, k * x.b⟩

@[expose, inline] def productNumerator (x y : Q3) : Q3 :=
  ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩

@[inline] def toFloat (x : Q3) : Float :=
  (floatOfInt x.a + Float.sqrt (floatOfNat 3) * floatOfInt x.b) / floatOfNat 2

instance : Add Q3 := ⟨add⟩
instance : Sub Q3 := ⟨sub⟩
instance : Neg Q3 := ⟨neg⟩

end Q3

end TessellaExact
