module

public import TessellaExact.QuadraticInt
public import TessellaNative.FloatOf

public section

namespace TessellaExact.QuadraticInt

variable {d : Int}

@[inline] def toFloat (sqrtD : Float) (x : QuadraticInt d) : Float :=
  floatOfInt x.a + sqrtD * floatOfInt x.b

@[inline] def toHalfFloat (sqrtD : Float) (x : QuadraticInt d) : Float :=
  (floatOfInt x.a + sqrtD * floatOfInt x.b) / floatOfNat 2

end TessellaExact.QuadraticInt
