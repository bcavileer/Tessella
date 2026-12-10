module

public import TessellaExact.Rhombitrihexagonal
meta import Vir.Attributes

public section

namespace TessellaWasm.Generator

open TessellaExact

@[vir_export]
def rhombitrihexagonal
    (minX minY maxX maxY tileSize : Float) : Array Float :=
  generateBoundsFloat minX minY maxX maxY tileSize

end TessellaWasm.Generator
