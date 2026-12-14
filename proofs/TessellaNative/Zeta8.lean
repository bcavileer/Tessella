module

public import TessellaExact.Zeta8
public import TessellaNative.FloatOf

public section

namespace TessellaExact.Zeta8

@[noinline] def invSqrtTwo : Float :=
  floatOfNat 1 / Float.sqrt (floatOfNat 2)

@[inline] def toFloatRe (x : Zeta8) : Float :=
  floatOfInt x.c0 + (floatOfInt x.c1 - floatOfInt x.c3) * invSqrtTwo

@[inline] def toFloatIm (x : Zeta8) : Float :=
  floatOfInt x.c2 + (floatOfInt x.c1 + floatOfInt x.c3) * invSqrtTwo

end TessellaExact.Zeta8
