module

public import TessellaExact.PeriodicTilings
public import TessellaExact.Rhombitrihexagonal

/-!
# Periodic generator configuration

The exact periodic cells remain the source of the lattice and polygon vertices.
Floating-point transforms are applied only at the output boundary.
-/

public section

namespace TessellaExact.PeriodicGenerator

structure Frame where
  xx : Float
  xy : Float
  yx : Float
  yy : Float
  tx : Float := 0.0
  ty : Float := 0.0

def Frame.vector (f : Frame) (x y : Float) : Float × Float :=
  (f.xx * x + f.xy * y, f.yx * x + f.yy * y)

def Frame.point (f : Frame) (x y : Float) : Float × Float :=
  let (x', y') := f.vector x y
  (x' + f.tx, y' + f.ty)

/-- The pointy hexagon orientation is a quarter turn of the flat orientation.
The operation is polymorphic so the generator and shader expression builder
use the same transform. -/
@[expose] def hexOrient {α : Type} (neg : α → α) (pointy : Bool) (x y : α) : α × α :=
  if pointy then (neg y, x) else (x, y)

def pointFloat {d : Int} (sqrtD : Float) (point : PointQ d) : Float × Float :=
  (point.x.toFloat sqrtD, point.y.toFloat sqrtD)

@[expose] def fitsInt64 (value : Int) : Bool :=
  Int64.minValue.toInt ≤ value && value ≤ Int64.maxValue.toInt

@[expose] def pointFitsInt64 {d : Int} (point : PointQ d) : Bool :=
  fitsInt64 point.x.a && fitsInt64 point.x.b &&
    fitsInt64 point.y.a && fitsInt64 point.y.b

def tileKind (tiling tile sides : Nat) : Nat :=
  match tiling with
  | 0 | 2 => 0
  | 1 | 3 => tile
  | 4 | 5 | 7 => if tile == 0 then 0 else 1
  | 6 => if sides == 6 then 1 else 0
  | 8 => if sides == 4 then 0 else 1
  | 10 => if sides == 6 then 0 else if sides == 4 then 1 else 2
  | _ => if sides == 6 then 0 else if sides == 4 then 1 else 2

/-- Output frame shared by the periodic generator and shader metadata. -/
def periodicFrame (tiling variant : Nat) (size : Float) : Option Frame :=
  let sqrt3 := Float.sqrt 3.0
  let half := size / 2.0
  let plain : Frame := ⟨half, 0.0, 0.0, half, 0.0, 0.0⟩
  match tiling with
  | 0 =>
    if variant != 0 then none
    else some ⟨size, 0.0, 0.0, size, 0.0, 0.0⟩
  | 1 =>
    let (base, apexX, apexY) :=
      match variant with
      | 0 => (1.0, 0.5, sqrt3 / 2.0)
      | 1 => (0.8, 0.4, 1.2)
      | 2 => (1.1, 1.1 * 0.3, 0.9)
      | _ => (0.0, 0.0, 0.0)
    if 2 < variant then none
    else some ⟨half * base, half * (2.0 * apexX - base) / sqrt3,
      0.0, half * 2.0 * apexY / sqrt3, 0.0, 0.0⟩
  | 2 =>
    if 1 < variant then none
    else
      let (xx, yx) := hexOrient Neg.neg (variant == 0) half 0.0
      let (xy, yy) := hexOrient Neg.neg (variant == 0) 0.0 half
      some ⟨xx, xy, yx, yy, 0.0, 0.0⟩
  | 4 | 5 | 7 | 9 => if variant == 0 then some plain else none
  | 10 => if variant == 0 then
      some ⟨size / 4.0, 0.0, 0.0, size / 4.0, 0.0, 0.0⟩
    else none
  | 6 =>
    if 1 < variant then none
    else some (if variant == 0 then plain else ⟨half, 0.0, 0.0, -half, 0.0, 0.0⟩)
  | 8 =>
    if 1 < variant then none
    else
      let cos := Float.sqrt (2.0 + sqrt3) / 2.0
      let sin := Float.sqrt (2.0 - sqrt3) / 2.0
      let sign := if variant == 0 then 1.0 else -1.0
      some ⟨half * cos, -half * sin, sign * half * sin,
        sign * half * cos, -half * (cos - sin), -sign * half * (sin + cos)⟩
  | _ => none

/-- Generate transformed exact cells in a conservative guarded window. The
result includes padded cells; the host filters against the viewport. -/
def render {d : Int} (spec : PeriodicSpec d) (sqrtD : Float) (frame : Frame)
    (tiling : Nat) (minX minY maxX maxY : Float) (maxCells : Nat) :
    Option FloatArray := Id.run do
  if !pointFitsInt64 spec.latticeU || !pointFitsInt64 spec.latticeV then return none
  let (ux, uy) := pointFloat sqrtD spec.latticeU
  let (vx, vy) := pointFloat sqrtD spec.latticeV
  let (ux, uy) := frame.vector ux uy
  let (vx, vy) := frame.vector vx vy
  let mut reach := 0.0
  for tile in spec.cellTiles do
    for point in tile.vertices do
      if !pointFitsInt64 point then return none
      let (x, y) := pointFloat sqrtD point
      let (x, y) := frame.point x y
      if !x.isFinite || !y.isFinite then return none
      reach := max reach (max x.abs y.abs)
  let some window :=
    PeriodicSpec.boundsWindowFloat ux uy vx vy minX minY maxX maxY reach maxCells
    | return none
  let countI := Int.toNat (window.maxI - window.minI) + 1
  let countJ := Int.toNat (window.maxJ - window.minJ) + 1
  let mut floatsPerCell := 0
  for tile in spec.cellTiles do
    floatsPerCell := floatsPerCell + 2 + 2 * tile.vertices.size
  let capacity := countI * countJ * floatsPerCell
  let mut result := FloatArray.emptyWithCapacity capacity
  for di in [0:countI] do
    let i := window.minI + Int.ofNat di
    for dj in [0:countJ] do
      let j := window.minJ + Int.ofNat dj
      let offset := spec.cellOffset i j
      for tileIndex in [0:spec.cellTiles.size] do
        let tile := spec.cellTiles[tileIndex]!
        result := result.push (floatOfNat (tileKind tiling tileIndex tile.sides))
        result := result.push (floatOfNat tile.vertices.size)
        for point in tile.vertices do
          let point := point + offset
          if !pointFitsInt64 point then return none
          let (x, y) := pointFloat sqrtD point
          let (x, y) := frame.point x y
          if !x.isFinite || !y.isFinite then return none
          result := result.push x
          result := result.push y
  return some result

/-- Operations used by the parameterized cut-square cell. -/
structure CutSquareOps (α : Type) where
  zero : α
  two : α
  sqrtTwo : α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α
  neg : α → α

/-- Cut-square parameters and vertices, shared by the CPU and shader emitters. -/
@[expose] def cutSquareCell {α : Type} (op : CutSquareOps α) (size level : α) :
    α × α × Array (Nat × Array (α × α)) :=
  let a := op.mul size op.two
  let c := op.mul level (op.div a (op.add op.two op.sqrtTwo))
  let octagon := #[(c, op.zero), (op.sub a c, op.zero), (a, c), (a, op.sub a c),
    (op.sub a c, a), (c, a), (op.zero, op.sub a c), (op.zero, c)]
  let diamond := #[(c, op.zero), (op.zero, c), (op.neg c, op.zero), (op.zero, op.neg c)]
  (a, c, #[(0, octagon), (1, diamond)])

/-- Cut-square cells use Float parameters at the output boundary, since an
arbitrary slider value is not necessarily in `ℤ[√2]`. -/
def renderTruncatedSquare (minX minY maxX maxY size level : Float)
    (maxCells : Nat) : Option FloatArray := Id.run do
  let ops : CutSquareOps Float :=
    ⟨0.0, 2.0, Float.sqrt 2.0, (· + ·), (· - ·), (· * ·), (· / ·), Neg.neg⟩
  let (a, c, tiles) := cutSquareCell ops size level
  if !a.isFinite || !c.isFinite then return none
  if c < 1.0e-9 then
    return render squareSpec (Float.sqrt 2.0) ⟨a, 0.0, 0.0, a, 0.0, 0.0⟩
      0 minX minY maxX maxY maxCells
  let some window :=
    PeriodicSpec.boundsWindowFloat a 0.0 0.0 a minX minY maxX maxY a maxCells
    | return none
  let mut result := FloatArray.emptyWithCapacity 0
  let countI := Int.toNat (window.maxI - window.minI) + 1
  let countJ := Int.toNat (window.maxJ - window.minJ) + 1
  for di in [0:countI] do
    let i := window.minI + Int.ofNat di
    for dj in [0:countJ] do
      let j := window.minJ + Int.ofNat dj
      if !fitsInt64 i || !fitsInt64 j then return none
      let x0 := floatOfInt i * a
      let y0 := floatOfInt j * a
      for (kind, vertices) in tiles do
        result := result.push (floatOfNat kind)
        result := result.push (floatOfNat vertices.size)
        for (x, y) in vertices do
          let x := x + x0
          let y := y + y0
          if !x.isFinite || !y.isFinite then return none
          result := result.push x
          result := result.push y
  return some result

/-- Stable IDs follow the periodic registry order, from square (0) through
truncated trihexagonal (10). Variant 0 is the UI default; variant 1 is the
second choice, and triangular variant 2 is scalene. -/
@[expose] def generate (tiling variant : Nat) (param minX minY maxX maxY size : Float)
    (maxCells : Nat) : Option FloatArray := do
  if ![param, minX, minY, maxX, maxY, size].all Float.isFinite ||
      size <= 0.0 || maxX < minX || maxY < minY then
    none
  else
    let sqrt3 := Float.sqrt 3.0
    match tiling with
    | 0 =>
      let frame ← periodicFrame tiling variant size
      render squareSpec (Float.sqrt 2.0) frame tiling minX minY maxX maxY maxCells
    | 1 =>
      let frame ← periodicFrame tiling variant size
      render triangularSpec sqrt3 frame tiling minX minY maxX maxY maxCells
    | 2 =>
      let frame ← periodicFrame tiling variant size
      render hexagonalSpec sqrt3 frame tiling minX minY maxX maxY maxCells
    | 3 =>
      if variant != 0 || param < 0.0 || 1.0 < param then none
      else renderTruncatedSquare minX minY maxX maxY size param maxCells
    | 4 =>
      let frame ← periodicFrame tiling variant size
      render trihexagonalSpec sqrt3 frame tiling minX minY maxX maxY maxCells
    | 5 =>
      let frame ← periodicFrame tiling variant size
      render elongatedTriangularSpec sqrt3 frame tiling minX minY maxX maxY maxCells
    | 6 =>
      let frame ← periodicFrame tiling variant size
      render snubHexagonalSpec sqrt3 frame tiling minX minY maxX maxY maxCells
    | 7 =>
      let frame ← periodicFrame tiling variant size
      render truncatedHexagonalSpec sqrt3 frame tiling minX minY maxX maxY maxCells
    | 8 =>
      let frame ← periodicFrame tiling variant size
      render snubSquareSpec sqrt3 frame tiling minX minY maxX maxY maxCells
    | 9 =>
      let frame ← periodicFrame tiling variant size
      render rhombitrihexagonalSpec sqrt3 frame tiling minX minY maxX maxY maxCells
    | 10 =>
      let frame ← periodicFrame tiling variant size
      render truncatedTrihexagonalSpec sqrt3 frame tiling minX minY maxX maxY maxCells
    | _ => none

end TessellaExact.PeriodicGenerator
