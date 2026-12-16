module

public import Tessella.Exact.Algebra.Zeta10
public import Tessella.Native.FloatUtil


/-!
# Tessella.Native.Algebra.Zeta10

* **Assurance tier:** Runtime / native boundary (Mathlib-free, allows {name}`Float`).
* **Proof boundary:** Host-facing {name}`Float` conversion, viewport guards, or C export; exact mathematical properties are proved in {lit}`Tessella.Proofs`.
-/

public section

namespace Tessella.Native.Zeta10

open Tessella.Exact Tessella.Native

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

-- Rounded values of 2^128 times the indicated trigonometric constants.
-- Sum in exact integers before converting: separate Float products can
-- catastrophically cancel at large subdivision depths.
@[noinline] def conversionScale : Int := 340282366920938463463374607431768211456
@[noinline] def fixedCos36 : Int := 275294217725170668314555488657890272282
@[noinline] def fixedCos72 : Int := 105153034264701436582868184942006166554
@[noinline] def fixedSin36 : Int := 200012956891303727477613065983508459698
@[noinline] def fixedSin72 : Int := 323627762440496938636822228795364081610

@[noinline] def fixedToFloat (value : Int) : Float :=
  Float.ofInt value / 340282366920938463463374607431768211456.0

@[inline] def smallForFloat (x : Tessella.Exact.Zeta10) : Bool :=
  -4096 ≤ x.c0 && x.c0 ≤ 4096 && -4096 ≤ x.c1 && x.c1 ≤ 4096 &&
  -4096 ≤ x.c2 && x.c2 ≤ 4096 && -4096 ≤ x.c3 && x.c3 ≤ 4096

@[inline] def fastToFloatRe (x : Tessella.Exact.Zeta10) : Float :=
  floatOfInt x.c0 + floatOfInt x.c1 * cosPiOverFive +
    floatOfInt x.c2 * cosTwoPiOverFive + floatOfInt x.c3 * cosThreePiOverFive

@[inline] def fastToFloatIm (x : Tessella.Exact.Zeta10) : Float :=
  floatOfInt x.c1 * sinPiOverFive + floatOfInt x.c2 * sinTwoPiOverFive +
    floatOfInt x.c3 * sinThreePiOverFive

/-- Floating conversion is only the host boundary, not part of exact equality. -/
@[inline] def toFloatRe (x : Tessella.Exact.Zeta10) : Float :=
  if smallForFloat x then
    fastToFloatRe x
  else
    fixedToFloat (x.c0 * conversionScale + x.c1 * fixedCos36 +
      (x.c2 - x.c3) * fixedCos72)

/-- Convert the imaginary part to a host Float at the execution boundary. -/
@[inline] def toFloatIm (x : Tessella.Exact.Zeta10) : Float :=
  if smallForFloat x then
    fastToFloatIm x
  else
    fixedToFloat (x.c1 * fixedSin36 + (x.c2 + x.c3) * fixedSin72)

end Tessella.Native.Zeta10
