module

public import TessellaExact.Rhombitrihexagonal
public import TessellaExact.P2
public import TessellaExact.P3
public import TessellaExact.PeriodicGenerator
public import TessellaExact.AmmannBeenker

/-!
# Native core entry points

The generators exposed to a C host return flat arrays in the generator
boundary format: for each tile
`[kind, vertexCount, x0, y0, ..., xN, yN]`, as one flat array of doubles.

* 3.4.6.4: kind `0` hexagon, `1` square, `2` triangle.
* Ammann–Beenker: kind `0` square, `1` rhombus.
* P2: kind `0` kite, `1` dart; a paired quad is `[a1, seam-b, a2, seam-c]` and an
  unmatched boundary half is the triangle `[a, b, c]`.

Dependencies are kept to the exact generators (`Init` and `Std` only, no
Mathlib), so the generated C needs only Lean's runtime and standard library.
`native/bridge.c` initialises the runtime and calls these functions.
-/

public section

namespace TessellaNative

open TessellaExact

/-- Largest P2 subdivision depth a host may request. -/
@[expose] def maxP2Depth : UInt32 := 16

/-- The largest rotation: `ζ₁₀ ^ 9`, the last of ten 36° steps. -/
@[expose] def maxP2RotationSteps : UInt32 := 9

/-- Most half-triangles any subdivision level may retain before the request is
refused. Pruning keeps normal requests far below this; a box that does not
prune (for example an infinite one) would otherwise grow without bound. -/
@[expose] def maxP2Halves : Nat := 1000000

/-- Most lattice cells (six tiles each) a 3.4.6.4 request may generate. -/
@[expose] def maxRhombitrihexagonalCells : Nat := 250000

/-- Limit the largest periodic response before allocating its tile buffer. -/
@[expose] def maxPeriodicCells : Nat := 50000

/-- Bound multigrid work and the exact tiles retained before rendering. -/
@[expose] def maxAmmannCandidates : Nat := 500000
@[expose] def maxAmmannTiles : Nat := 150000

/-- Every input is finite, so no NaN or infinity reaches the generators. -/
@[expose] def allFinite (values : List Float) : Bool := values.all Float.isFinite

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

/-- Merge exact P2 halves and write them into the host `FloatArray` format. -/
@[expose] def renderP2Halves (scale : Float) (halves : List P2.ExactHalf) : FloatArray := Id.run do
  let mut result := FloatArray.emptyWithCapacity 0
  for tile in P2.mergeHalves halves do
    result := result.push (floatOfNat tile.kind.toNat)
    result := result.push (floatOfNat tile.vertices.size)
    for vertex in tile.vertices do
      let re := vertex.toFloatRe
      let im := vertex.toFloatIm
      result := result.push (scale * re)
      result := result.push (scale * im)
  return result

/-- Pruned exact P2 tiles. The wheel is generated exactly at radius 1, rotated
exactly by `rotationSteps` steps of 36° (`ζ₁₀ ^ rotationSteps`, from 0 to 9), and
pruned against the box in that unit host-aligned space; `scale` maps the output
into host space. Non-finite input, an inverted box, a rotation above
`maxP2RotationSteps`, a depth above `maxP2Depth` or a level retaining more than
`maxP2Halves` returns an empty array. -/
@[expose] def penroseP2Floats
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : FloatArray := Id.run do
  let empty := FloatArray.emptyWithCapacity 0
  if !allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY then
    return empty
  let box : P2.FloatBox := ⟨minX, minY, maxX, maxY⟩
  let mut halves := P2.rotatedWheel rotationSteps.toNat 1
  for _ in [0:depth.toNat] do
    halves := P2.subdividePruned halves box
    if maxP2Halves < halves.length then return empty
  return renderP2Halves scale halves

/-- Merge exact P3 halves and write them into the host `FloatArray` format. -/
@[expose] def renderP3Halves (scale : Float) (halves : List P3.ExactHalf) : FloatArray := Id.run do
  let mut result := FloatArray.emptyWithCapacity 0
  for tile in P3.mergeHalves halves do
    result := result.push (floatOfNat tile.kind.toNat)
    result := result.push (floatOfNat tile.vertices.size)
    for vertex in tile.vertices do
      let re := P3.toFloatReShifted vertex
      let im := P3.toFloatImShifted vertex
      result := result.push (scale * re)
      result := result.push (scale * im)
  return result

/-- Pruned exact P3 tiles. The wheel is generated exactly at radius 1, rotated
exactly by `rotationSteps` steps of 36° (`ζ₁₀ ^ rotationSteps`, from 0 to 9),
shifted by `-π/10` at the Float boundary to match the host frame, and pruned
against the box in that unit space; `scale` maps the output into host space. -/
@[expose] def penroseP3Floats
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : FloatArray := Id.run do
  let empty := FloatArray.emptyWithCapacity 0
  if !allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY then
    return empty
  let box : P2.FloatBox := ⟨minX, minY, maxX, maxY⟩
  let mut halves := P3.rotatedWheel rotationSteps.toNat 1
  for _ in [0:depth.toNat] do
    halves := P3.subdividePruned halves box
    if maxP2Halves < halves.length then return empty
  return renderP3Halves scale halves

end TessellaNative

/-- `none` is an invalid, ambiguous or resource-limited request; `some` may
contain an empty array. -/
@[expose, export tessella_ammann_beenker]
def tessellaAmmannBeenker (minX minY maxX maxY tileSize : Float) : Option FloatArray := do
  let tiles ← TessellaExact.AmmannBeenker.generate minX minY maxX maxY tileSize
    TessellaNative.maxAmmannCandidates TessellaNative.maxAmmannTiles
  TessellaExact.AmmannBeenker.render tileSize tiles

/-- Empty results denote rejected periodic requests at the C boundary. -/
@[export tessella_periodic]
def tessellaPeriodic (tiling variant : UInt32)
    (param minX minY maxX maxY tileSize : Float) : FloatArray :=
  (TessellaExact.PeriodicGenerator.generate tiling.toNat variant.toNat param minX minY maxX maxY
    tileSize TessellaNative.maxPeriodicCells).getD (FloatArray.emptyWithCapacity 0)

/-- C entry point: `lean_object *tessella_rhombitrihexagonal(double minX, double
minY, double maxX, double maxY, double tileSize)`. -/
@[export tessella_rhombitrihexagonal]
def tessellaRhombitrihexagonal
    (minX minY maxX maxY tileSize : Float) : FloatArray :=
  TessellaNative.rhombitrihexagonalFloats minX minY maxX maxY tileSize

/-- C entry point: `lean_object *tessella_penrose_p2(double scale, uint32_t
rotationSteps, uint32_t depth, double minX, double minY, double maxX, double maxY)`. -/
@[export tessella_penrose_p2]
def tessellaPenroseP2
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : FloatArray :=
  TessellaNative.penroseP2Floats scale rotationSteps depth minX minY maxX maxY

/-- C entry point: `lean_object *tessella_penrose_p3(double scale, uint32_t
rotationSteps, uint32_t depth, double minX, double minY, double maxX, double maxY)`. -/
@[export tessella_penrose_p3]
def tessellaPenroseP3
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : FloatArray :=
  TessellaNative.penroseP3Floats scale rotationSteps depth minX minY maxX maxY
