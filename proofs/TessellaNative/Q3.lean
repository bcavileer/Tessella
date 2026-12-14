module

public import TessellaExact.Q3
public import TessellaNative.FloatOf

public section

namespace TessellaExact.Q3

@[inline] def toFloat (x : Q3) : Float :=
  (floatOfInt x.a + Float.sqrt (floatOfNat 3) * floatOfInt x.b) / floatOfNat 2

end TessellaExact.Q3
