import TessellaExact.Rhombitrihexagonal
import TessellaExact.P2

/-!
# Native core entry points

The exact generators exposed to a C host as two exported functions that return
a `FloatArray` in the generator boundary format: for each tile
`[kind, vertexCount, x0, y0, ..., xN, yN]`, as one flat array of doubles.

* 3.4.6.4: kind `0` hexagon, `1` square, `2` triangle.
* P2: kind `0` kite, `1` dart; a paired quad is `[a1, seam-b, a2, seam-c]` and an
  unmatched boundary half is the triangle `[a, b, c]`.

Dependencies are kept to the exact generators (`Init` and `Std` only, no
Mathlib), so the generated C needs only Lean's runtime and standard library.
`native/bridge.c` initialises the runtime and calls these functions.
-/

namespace TessellaNative

open TessellaExact

/-- Largest P2 subdivision depth a host may request. -/
def maxP2Depth : Float := 16.0

/-- The largest rotation: `ζ₁₀ ^ 9`, the last of ten 36° steps. -/
def maxP2RotationSteps : Float := 9.0

/-- Most half-triangles any subdivision level may retain before the request is
refused. Pruning keeps normal requests far below this; a box that does not
prune (for example an infinite one) would otherwise grow without bound. -/
def maxP2Halves : Nat := 1000000

/-- Most lattice cells (six tiles each) a 3.4.6.4 request may generate. -/
def maxRhombitrihexagonalCells : Nat := 250000

/-- Every input is finite, so no NaN or infinity reaches the generators. -/
def allFinite (values : List Float) : Bool := values.all Float.isFinite

def rhombitrihexagonalKind (sides : Nat) : Float :=
  floatOfNat (if sides == 6 then 0 else if sides == 4 then 1 else 2)

/-- 3.4.6.4 tiles intersecting the lattice window around the given bounds,
scaled by `tileSize`. Non-finite input, an inverted box or a request over
`maxRhombitrihexagonalCells` returns an empty array. -/
def rhombitrihexagonalFloats
    (minX minY maxX maxY tileSize : Float) : FloatArray := Id.run do
  let mut result := FloatArray.emptyWithCapacity 0
  if !allFinite [minX, minY, maxX, maxY, tileSize] || tileSize <= 0.0 ||
      maxX < minX || maxY < minY ||
      maxRhombitrihexagonalCells < boundsCellCount minX minY maxX maxY tileSize then
    return result
  for tile in generateBounds minX minY maxX maxY tileSize do
    result := result.push (rhombitrihexagonalKind tile.sides)
    result := result.push (floatOfNat tile.vertices.size)
    for vertex in tile.vertices do
      result := result.push (tileSize * vertex.x.toFloat)
      result := result.push (tileSize * vertex.y.toFloat)
  return result

/-- Pruned exact P2 tiles. The wheel is generated exactly at radius 1, rotated
exactly by `rotationSteps` steps of 36° (`ζ₁₀ ^ rotationSteps`, from 0 to 9), and
pruned against the box in that unit host-aligned space; `scale` maps the output
into host space. Non-finite input, a rotation that is not a whole number of steps
from 0 to 9, an inverted box, a depth above `maxP2Depth` or a level retaining
more than `maxP2Halves` returns an empty array. -/
def penroseP2Floats
    (scale rotationSteps depth minX minY maxX maxY : Float) : FloatArray := Id.run do
  let mut result := FloatArray.emptyWithCapacity 0
  if !allFinite [scale, rotationSteps, depth, minX, minY, maxX, maxY] ||
      scale <= 0.0 || depth < 0.0 || maxP2Depth < depth ||
      rotationSteps < 0.0 || maxP2RotationSteps < rotationSteps ||
      floatOfInt (floatFloorInt rotationSteps) != rotationSteps ||
      maxX < minX || maxY < minY then
    return result
  let box : P2.FloatBox := ⟨minX, minY, maxX, maxY⟩
  let mut halves := P2.rotatedWheel (Int.toNat (floatFloorInt rotationSteps)) 1
  for _ in [0:Int.toNat (floatFloorInt depth)] do
    halves := P2.subdividePruned halves box
    if maxP2Halves < halves.length then return result
  for tile in P2.mergeHalves halves do
    result := result.push (floatOfNat tile.kind.toNat)
    result := result.push (floatOfNat tile.vertices.size)
    for vertex in tile.vertices do
      let re := vertex.toFloatRe
      let im := vertex.toFloatIm
      result := result.push (scale * re)
      result := result.push (scale * im)
  return result

end TessellaNative

/-- C entry point: `lean_object *tessella_rhombitrihexagonal(double minX, double
minY, double maxX, double maxY, double tileSize)`. -/
@[export tessella_rhombitrihexagonal]
def tessellaRhombitrihexagonal
    (minX minY maxX maxY tileSize : Float) : FloatArray :=
  TessellaNative.rhombitrihexagonalFloats minX minY maxX maxY tileSize

/-- C entry point: `lean_object *tessella_penrose_p2(double scale, double
rotationSteps, double depth, double minX, double minY, double maxX, double maxY)`. -/
@[export tessella_penrose_p2]
def tessellaPenroseP2
    (scale rotationSteps depth minX minY maxX maxY : Float) : FloatArray :=
  TessellaNative.penroseP2Floats scale rotationSteps depth minX minY maxX maxY
