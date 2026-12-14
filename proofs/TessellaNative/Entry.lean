module

public import TessellaNative.P2
public import TessellaNative.P3
public import TessellaNative.PeriodicGenerator
public import TessellaNative.AmmannBeenker
public import TessellaNative.AmmannBeenkerWindow
public import TessellaNative.P1Generator
public import TessellaNative.E8
public import TessellaNative.Zeta10

/-!
# Native core entry points

The generators exposed to a C host return flat arrays in the generator
boundary format: for each tile
`[kind, vertexCount, x0, y0, ..., xN, yN]`, as one flat array of doubles.

* Periodic tilings: kinds follow each generator's registered tile types.
* Ammann–Beenker: kind `0` square, `1` rhombus.
* P1: kind `0` pentagon, `1` star, `2` boat, `3` diamond.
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
@[expose] def maxP2Depth : UInt32 := 48

/-- The largest rotation: `ζ₁₀ ^ 9`, the last of ten 36° steps. -/
@[expose] def maxP2RotationSteps : UInt32 := 9

/-- Most half-triangles any subdivision level may retain before the request is
refused. Pruning keeps normal requests far below this; a box that does not
prune (for example an infinite one) would otherwise grow without bound. -/
@[expose] def maxP2Halves : Nat := 1000000

/-- Bound multigrid work and the exact tiles retained before rendering. -/
@[expose] def maxAmmannCandidates : Nat := 500000
@[expose] def maxAmmannTiles : Nat := 150000
@[expose] def maxAmmannWindowCandidates : Nat := 1000000

/-- Limits for P1 subdivision and temporary children. -/
@[expose] def maxP1Tiles : Nat := 50000
@[expose] def maxP1Children : Nat := 200000

/-- Every input is finite, so no NaN or infinity reaches the generators. -/
@[expose] def allFinite (values : List Float) : Bool := values.all Float.isFinite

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
`maxP2Halves` returns `none`. -/
@[expose] def penroseP2Checked
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : Option FloatArray := Id.run do
  if !allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY then
    return none
  let box : P2.FloatBox := ⟨minX, minY, maxX, maxY⟩
  let mut halves := P2.rotatedWheel rotationSteps.toNat 1
  for _ in [0:depth.toNat] do
    halves := P2.subdividePruned halves box
    if maxP2Halves < halves.length then return none
  return some (renderP2Halves scale halves)

@[expose] def penroseP2Floats
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : FloatArray :=
  (penroseP2Checked scale rotationSteps depth minX minY maxX maxY).getD
    (FloatArray.emptyWithCapacity 0)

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
@[expose] def penroseP3Checked
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : Option FloatArray := Id.run do
  if !allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY then
    return none
  let box : P2.FloatBox := ⟨minX, minY, maxX, maxY⟩
  let mut halves := P3.rotatedWheel rotationSteps.toNat 1
  for _ in [0:depth.toNat] do
    halves := P3.subdividePruned halves box
    if maxP2Halves < halves.length then return none
  return some (renderP3Halves scale halves)

@[expose] def penroseP3Floats
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : FloatArray :=
  (penroseP3Checked scale rotationSteps depth minX minY maxX maxY).getD
    (FloatArray.emptyWithCapacity 0)

end TessellaNative

/-- Versioned exact E8 root graph; the result is not a polygon tile buffer. -/
@[export tessella_e8_graph]
def tessellaE8Graph (_ : Unit) : FloatArray :=
  TessellaExact.E8.graphPayload

/-- P1's exact frame is rotated by 90 degrees relative to the host frame. -/
@[expose] def TessellaNative.p1Plan (edge : Float) (depth : UInt32)
    (minX minY maxX maxY : Float) :
    Option (Float × Array TessellaExact.P1.PatchTile) := do
  if ![edge, minX, minY, maxX, maxY].all Float.isFinite ||
      edge <= 0.0 || maxX < minX || maxY < minY then none else
  let radius := edge / (2.0 * TessellaExact.Zeta10.sinPiOverFive)
  let unit := radius / 2.0
  if !unit.isFinite || unit <= 0.0 then none else
  let box : TessellaExact.P1.Box :=
    ⟨minY / unit, -maxX / unit, maxY / unit, -minX / unit⟩
  let tiles ← TessellaExact.P1.generate depth.toNat box
    TessellaNative.maxP1Tiles TessellaNative.maxP1Children
  some (radius, tiles)

/-- `none` indicates an invalid or resource-limited P1 request. -/
@[expose, export tessella_penrose_p1]
def tessellaPenroseP1 (edge : Float) (depth : UInt32)
    (minX minY maxX maxY : Float) : Option FloatArray := do
  let (radius, tiles) ← TessellaNative.p1Plan edge depth minX minY maxX maxY
  TessellaExact.P1.render radius tiles

/-- `none` is an invalid, ambiguous or resource-limited request; `some` may
contain an empty array. -/
@[expose, export tessella_ammann_beenker]
def tessellaAmmannBeenker (minX minY maxX maxY tileSize : Float) : Option FloatArray := do
  let tiles ← TessellaExact.AmmannBeenker.generate minX minY maxX maxY tileSize
    TessellaNative.maxAmmannCandidates TessellaNative.maxAmmannTiles
  TessellaExact.AmmannBeenker.render tileSize tiles

/-- `none` is an invalid or resource-limited cut-and-project request. -/
@[expose, export tessella_ammann_beenker_window]
def tessellaAmmannBeenkerWindow (minX minY maxX maxY tileSize : Float)
    (s0 s1 s2 s3 : Int32) : Option FloatArray := do
  let shift : TessellaExact.Zeta8 := ⟨s0.toInt, s1.toInt, s2.toInt, s3.toInt⟩
  let tiles ← TessellaExact.AmmannBeenkerWindow.generate minX minY maxX maxY tileSize
    shift TessellaNative.maxAmmannWindowCandidates TessellaNative.maxAmmannTiles
  TessellaExact.AmmannBeenker.render tileSize tiles

/-- `none` is an invalid or resource-limited request; `some` may be empty. -/
@[export tessella_periodic]
def tessellaPeriodic (tiling variant maxCells : UInt32)
    (param minX minY maxX maxY tileSize : Float) : Option FloatArray :=
  (TessellaExact.PeriodicGenerator.generate tiling.toNat variant.toNat param minX minY maxX maxY
    tileSize maxCells.toNat)

/-- C entry point: `lean_object *tessella_penrose_p2(double scale, uint32_t
rotationSteps, uint32_t depth, double minX, double minY, double maxX, double maxY)`. -/
@[export tessella_penrose_p2]
def tessellaPenroseP2
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : Option FloatArray :=
  TessellaNative.penroseP2Checked scale rotationSteps depth minX minY maxX maxY

/-- C entry point: `lean_object *tessella_penrose_p3(double scale, uint32_t
rotationSteps, uint32_t depth, double minX, double minY, double maxX, double maxY)`. -/
@[export tessella_penrose_p3]
def tessellaPenroseP3
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : Option FloatArray :=
  TessellaNative.penroseP3Checked scale rotationSteps depth minX minY maxX maxY
