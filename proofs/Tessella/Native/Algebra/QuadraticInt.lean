module

public import Tessella.Exact.Algebra.QuadraticInt
public import Tessella.Native.FloatUtil


/-!
# Tessella.Native.Algebra.QuadraticInt

* **Assurance tier:** Runtime / native boundary (Mathlib-free, allows {name}`Float`).
* **Proof boundary:** Host-facing {name}`Float` conversion, viewport guards, or C export; exact mathematical properties are proved in {lit}`Tessella.Proofs`.
-/

public section

namespace Tessella.Native.QuadraticInt

open Tessella.Exact Tessella.Native

variable {d : Int}

@[inline] def toFloat (sqrtD : Float) (x : Tessella.Exact.QuadraticInt d) : Float :=
  floatOfInt x.a + sqrtD * floatOfInt x.b

@[inline] def toHalfFloat (sqrtD : Float) (x : Tessella.Exact.QuadraticInt d) : Float :=
  (floatOfInt x.a + sqrtD * floatOfInt x.b) / floatOfNat 2

end Tessella.Native.QuadraticInt
