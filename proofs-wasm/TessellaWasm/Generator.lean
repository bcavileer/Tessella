module

public import TessellaExact.Rhombitrihexagonal
public import TessellaExact.P2
meta import Vir.Attributes

public section

namespace TessellaWasm.Generator

open TessellaExact

@[vir_export]
def rhombitrihexagonal
    (minX minY maxX maxY tileSize : Float) : Array Float :=
  generateBoundsFloat minX minY maxX maxY tileSize

/-- Fixed exact P2 depth used for cold/steady VIR startup checks. -/
@[vir_export]
def penroseP2Depth0 : Array Float :=
  TessellaExact.P2.generateFloats 1000 0

/-- Fixed exact P2 fixture with one subdivision level. -/
@[vir_export]
def penroseP2Depth1 : Array Float :=
  TessellaExact.P2.generateFloats 1000 1

/-- Fixed exact P2 fixture with two subdivision levels. -/
@[vir_export]
def penroseP2Depth2 : Array Float :=
  TessellaExact.P2.generateFloats 1000 2

/-- Fixed exact P2 fixture used for representative runtime measurement. -/
@[vir_export]
def penroseP2Depth3 : Array Float :=
  TessellaExact.P2.generateFloats 1000 3

/-- Parameterized exact P2 benchmark export. Invalid or oversized prototype
    inputs return an observable empty buffer rather than an unbounded workload. -/
@[vir_export]
def penroseP2 (radius depth : Float) : Array Float :=
  if radius <= 0.0 || depth < 0.0 || 4.0 < depth then
    #[]
  else
    TessellaExact.P2.generateFloats
      (TessellaExact.floatFloorInt radius)
      (Int.toNat (TessellaExact.floatFloorInt depth))

/-- Production-shaped exact P2 generation with per-level box pruning. The wheel
is generated exactly at radius 1; the pruning box is in that unit space, and
`scale` and `rotation` map the output into host space. Output records are
`[kind, vertexCount, x0, y0, ...]`. -/
@[vir_export]
def penroseP2Pruned
    (scale rotation depth minX minY maxX maxY : Float) : Array Float :=
  if scale <= 0.0 || depth < 0.0 || 7.0 < depth ||
      maxX < minX || maxY < minY then
    #[]
  else
    TessellaExact.P2.generateFloatsPruned 1
      (Int.toNat (TessellaExact.floatFloorInt depth))
      ⟨minX, minY, maxX, maxY⟩ scale rotation

end TessellaWasm.Generator
