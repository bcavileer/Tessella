module

public import TessellaExact.Rhombitrihexagonal
public import TessellaNative.FloatOf
public import TessellaNative.PeriodicLattice
public import TessellaNative.Q3

public section

namespace TessellaExact

def latticeCellAt (x y tileSize : Float) : Float × Float :=
  let sqrt3 := Float.sqrt 3.0
  let halfXStep := tileSize * (3.0 + sqrt3) / 2.0
  let halfYStep := tileSize * (1.0 + sqrt3) / 2.0
  let xIndex := x / halfXStep
  let yIndex := y / halfYStep
  ((xIndex + yIndex) / 2.0, (-xIndex + yIndex) / 2.0)

def floatFloorInt (value : Float) : Int :=
  value.floor.toInt64.toInt

def floatCeilInt (value : Float) : Int :=
  value.ceil.toInt64.toInt

/-- Maximum absolute lattice index accepted before `Float.toInt64` conversion,
keeping all coordinates well inside exact IEEE-754 integer range (`< 2^53`) and
preventing `Int64` saturation on extreme finite bounds. -/
def maxLatticeIndexFloat : Float := floatOfNat 1000000000000

/-- The inclusive lattice index window that `generateBounds` covers: a
lattice-coordinate rectangle that includes every corner of the bounds, with one
cell of padding for the tile extent. `none` for a non-positive tile size or
out-of-range/non-finite lattice coordinates. -/
def boundsWindow
    (minX minY maxX maxY tileSize : Float) : Option (Int × Int × Int × Int) :=
  if tileSize <= 0.0 then
    none
  else
    let corners := #[
      latticeCellAt minX minY tileSize,
      latticeCellAt maxX minY tileSize,
      latticeCellAt maxX maxY tileSize,
      latticeCellAt minX maxY tileSize
    ]
    let limit := maxLatticeIndexFloat
    let allSafe := corners.all (fun p =>
      p.1.isFinite && p.2.isFinite &&
      -limit <= p.1 && p.1 <= limit &&
      -limit <= p.2 && p.2 <= limit)
    if !allSafe then
      none
    else
      let indices := corners.foldl (fun (limits : Int × Int × Int × Int)
          (point : Float × Float) =>
        let (minI, maxI, minJ, maxJ) := limits
        (min minI (floatFloorInt point.1),
         max maxI (floatCeilInt point.1),
         min minJ (floatFloorInt point.2),
         max maxJ (floatCeilInt point.2))
      ) (Int64.maxValue.toInt, Int64.minValue.toInt,
         Int64.maxValue.toInt, Int64.minValue.toInt)
      let (minI, maxI, minJ, maxJ) := indices
      some (minI - 1, maxI + 1, minJ - 1, maxJ + 1)

/-- Number of lattice cells `generateBounds` generates; each holds six tiles. -/
def boundsCellCount (minX minY maxX maxY tileSize : Float) : Nat :=
  match boundsWindow minX minY maxX maxY tileSize with
  | none => 0
  | some (minI, maxI, minJ, maxJ) =>
    if maxI < minI || maxJ < minJ then 0
    else (Int.toNat (maxI - minI) + 1) * (Int.toNat (maxJ - minJ) + 1)

/-- Generate cells using a lattice-coordinate rectangle that includes every
corner of `bounds`, with one cell of padding for the tile extent. -/
def generateBounds
    (minX minY maxX maxY tileSize : Float) : Array Tile :=
  match boundsWindow minX minY maxX maxY tileSize with
  | none => #[]
  | some (minI, maxI, minJ, maxJ) => generateCells minI maxI minJ maxJ

/-- JS-facing flat buffer: each tile is
`[sideCount, vertexCount, x0, y0, x1, y1, ...]`, with world-space floats. -/
def generateBoundsFloat
    (minX minY maxX maxY tileSize : Float) : Array Float := Id.run do
  let mut result : Array Float := #[]
  for tile in generateBounds minX minY maxX maxY tileSize do
    result := result.push (floatOfNat tile.sides)
    result := result.push (floatOfNat tile.vertices.size)
    for point in tile.vertices do
      result := result.push (tileSize * point.x.toFloat)
      result := result.push (tileSize * point.y.toFloat)
  return result

end TessellaExact
