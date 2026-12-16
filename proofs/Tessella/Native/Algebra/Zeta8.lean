module

public import Tessella.Exact.Algebra.Zeta8
public import Tessella.Native.FloatUtil


/-!
# Tessella.Native.Algebra.Zeta8

* **Assurance tier:** Runtime / native boundary (Mathlib-free, allows {name}`Float`).
* **Proof boundary:** Host-facing {name}`Float` conversion, viewport guards, or C export; exact mathematical properties are proved in {lit}`Tessella.Proofs`.
-/

public section

namespace Tessella.Native.Zeta8

open Tessella.Exact Tessella.Native

@[noinline] def invSqrtTwo : Float :=
  floatOfNat 1 / Float.sqrt (floatOfNat 2)

@[inline] def toFloatRe (x : Tessella.Exact.Zeta8) : Float :=
  floatOfInt x.c0 + (floatOfInt x.c1 - floatOfInt x.c3) * invSqrtTwo

@[inline] def toFloatIm (x : Tessella.Exact.Zeta8) : Float :=
  floatOfInt x.c2 + (floatOfInt x.c1 + floatOfInt x.c3) * invSqrtTwo

end Tessella.Native.Zeta8
