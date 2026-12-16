module

public import Tessella.Native.Tilings.Penrose.P1
public import Tessella.Native.Tilings.Penrose.P2
public import Tessella.Native.Tilings.Penrose.P3
public import Tessella.Native.Tilings.Periodic.Generator
public import Tessella.Native.Tilings.AmmannBeenker.Multigrid
public import Tessella.Native.Tilings.AmmannBeenker.Window

/-!
# Native entry points for tilings generators

Exports flat-array `[kind, vertexCount, x0, y0, ..., xN, yN]` C entry points
for periodic, Ammann–Beenker, and Penrose P1/P2/P3 tilings.
-/

public section

namespace Tessella.Native

/-- Largest P2/P3 subdivision depth a host may request. -/
@[expose] def maxP2Depth : UInt32 := 48

/-- The largest rotation: {lit}`ζ₁₀ ^ 9`, the last of ten 36° steps. -/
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

/-- Merge exact P2 halves and write them into the host {name}`FloatArray` format. -/
@[expose] def renderP2Halves (scale : Float) (halves : List Tessella.Exact.P2.ExactHalf) :
    FloatArray := Id.run do
  let mut result := FloatArray.emptyWithCapacity 0
  for tile in Tessella.Exact.P2.mergeHalves halves do
    result := result.push (floatOfNat tile.kind.toNat)
    result := result.push (floatOfNat tile.vertices.size)
    for vertex in tile.vertices do
      let re := Tessella.Native.Zeta10.toFloatRe vertex
      let im := Tessella.Native.Zeta10.toFloatIm vertex
      result := result.push (scale * re)
      result := result.push (scale * im)
  return result

/-- Pruned exact P2 tiles. The wheel is generated exactly at radius 1, rotated
exactly by {name}`rotationSteps` steps of 36° ({lit}`ζ₁₀ ^ rotationSteps`, from 0 to 9), and
pruned against the box in that unit host-aligned space; {name}`scale` maps the output
into host space. Non-finite input, an inverted box, a rotation above
{name}`maxP2RotationSteps`, a depth above {name}`maxP2Depth` or a level retaining more than
{name}`maxP2Halves` returns {name}`none`. -/
@[expose] def penroseP2Checked
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : Option FloatArray := Id.run do
  if !allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY then
    return none
  let box : FloatBox := ⟨minX, minY, maxX, maxY⟩
  let mut halves := Tessella.Exact.P2.rotatedWheel rotationSteps.toNat 1
  for _ in [0:depth.toNat] do
    halves := Tessella.Native.P2.subdividePruned halves box
    if maxP2Halves < halves.length then return none
  return some (renderP2Halves scale halves)

@[expose] def penroseP2Floats
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : FloatArray :=
  (penroseP2Checked scale rotationSteps depth minX minY maxX maxY).getD
    (FloatArray.emptyWithCapacity 0)

/-- Merge exact P3 halves and write them into the host {name}`FloatArray` format. -/
@[expose] def renderP3Halves (scale : Float) (halves : List Tessella.Exact.P3.ExactHalf) :
    FloatArray := Id.run do
  let mut result := FloatArray.emptyWithCapacity 0
  for tile in Tessella.Exact.P3.mergeHalves halves do
    result := result.push (floatOfNat tile.kind.toNat)
    result := result.push (floatOfNat tile.vertices.size)
    for vertex in tile.vertices do
      let re := Tessella.Native.P3.toFloatReShifted vertex
      let im := Tessella.Native.P3.toFloatImShifted vertex
      result := result.push (scale * re)
      result := result.push (scale * im)
  return result

/-- Pruned exact P3 tiles. The wheel is generated exactly at radius 1, rotated
exactly by {name}`rotationSteps` steps of 36° ({lit}`ζ₁₀ ^ rotationSteps`, from 0 to 9),
shifted by {lit}`-π/10` at the Float boundary to match the host frame, and pruned
against the box in that unit space; {name}`scale` maps the output into host space. -/
@[expose] def penroseP3Checked
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : Option FloatArray := Id.run do
  if !allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY then
    return none
  let box : FloatBox := ⟨minX, minY, maxX, maxY⟩
  let mut halves := Tessella.Exact.P3.rotatedWheel rotationSteps.toNat 1
  for _ in [0:depth.toNat] do
    halves := Tessella.Native.P3.subdividePruned halves box
    if maxP2Halves < halves.length then return none
  return some (renderP3Halves scale halves)

@[expose] def penroseP3Floats
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : FloatArray :=
  (penroseP3Checked scale rotationSteps depth minX minY maxX maxY).getD
    (FloatArray.emptyWithCapacity 0)

/-- P1's exact frame is rotated by 90 degrees relative to the host frame. -/
@[expose] def p1Plan (edge : Float) (depth : UInt32)
    (minX minY maxX maxY : Float) :
    Option (Float × Array Tessella.Exact.P1.PatchTile) := do
  if ![edge, minX, minY, maxX, maxY].all Float.isFinite ||
      edge <= 0.0 || maxX < minX || maxY < minY then none else
  let radius := edge / (2.0 * Tessella.Native.Zeta10.sinPiOverFive)
  let unit := radius / 2.0
  if !unit.isFinite || unit <= 0.0 then none else
  let box : Tessella.Native.P1.Box :=
    ⟨minY / unit, -maxX / unit, maxY / unit, -minX / unit⟩
  let tiles ← Tessella.Native.P1.generate depth.toNat box maxP1Tiles maxP1Children
  some (radius, tiles)

end Tessella.Native

/-- {name}`none` indicates an invalid or resource-limited P1 request. -/
@[expose, export tessella_penrose_p1]
def tessellaPenroseP1 (edge : Float) (depth : UInt32)
    (minX minY maxX maxY : Float) : Option FloatArray := do
  let (radius, tiles) ← Tessella.Native.p1Plan edge depth minX minY maxX maxY
  Tessella.Native.P1.render radius tiles

/-- {name}`none` is an invalid, ambiguous or resource-limited request; {name}`some` may
contain an empty array. -/
@[expose, export tessella_ammann_beenker]
def tessellaAmmannBeenker (minX minY maxX maxY tileSize : Float) : Option FloatArray := do
  let tiles ← Tessella.Native.AmmannBeenker.generate minX minY maxX maxY tileSize
    Tessella.Native.maxAmmannCandidates Tessella.Native.maxAmmannTiles
  Tessella.Native.AmmannBeenker.render tileSize tiles

/-- {name}`none` is an invalid or resource-limited cut-and-project request. -/
@[expose, export tessella_ammann_beenker_window]
def tessellaAmmannBeenkerWindow (minX minY maxX maxY tileSize : Float)
    (s0 s1 s2 s3 : Int32) : Option FloatArray := do
  let shift : Tessella.Exact.Zeta8 := ⟨s0.toInt, s1.toInt, s2.toInt, s3.toInt⟩
  let tiles ← Tessella.Native.AmmannBeenkerWindow.generate minX minY maxX maxY tileSize
    shift Tessella.Native.maxAmmannWindowCandidates Tessella.Native.maxAmmannTiles
  Tessella.Native.AmmannBeenker.render tileSize tiles

/-- {name}`none` is an invalid or resource-limited request; {name}`some` may be empty. -/
@[export tessella_periodic]
def tessellaPeriodic (tiling variant maxCells : UInt32)
    (param minX minY maxX maxY tileSize : Float) : Option FloatArray :=
  Tessella.Native.PeriodicGenerator.generate tiling.toNat variant.toNat param
    minX minY maxX maxY tileSize maxCells.toNat

/-- C entry point: `lean_object *tessella_penrose_p2(double scale, uint32_t
rotationSteps, uint32_t depth, double minX, double minY, double maxX, double maxY)`. -/
@[export tessella_penrose_p2]
def tessellaPenroseP2
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : Option FloatArray :=
  Tessella.Native.penroseP2Checked scale rotationSteps depth minX minY maxX maxY

/-- C entry point: `lean_object *tessella_penrose_p3(double scale, uint32_t
rotationSteps, uint32_t depth, double minX, double minY, double maxX, double maxY)`. -/
@[export tessella_penrose_p3]
def tessellaPenroseP3
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float) : Option FloatArray :=
  Tessella.Native.penroseP3Checked scale rotationSteps depth minX minY maxX maxY
