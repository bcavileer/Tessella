module

public import TessellaExact.Q3
public import TessellaExact.PeriodicLattice

public section

namespace TessellaExact

/-- Exact `3.4.6.4` rhombitrihexagonal periodic specification over doubled
`ℤ[√3]` coordinates (edge length 2 in `ℤ[√3]`, i.e. 1 after dividing by 2). -/
@[expose] def rhombiHexVertices : Array (PointQ 3) := #[
  ⟨⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 0⟩, ⟨0, 1⟩⟩,
  ⟨⟨-1, 0⟩, ⟨0, 1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 0⟩, ⟨0, -1⟩⟩,
  ⟨⟨1, 0⟩, ⟨0, -1⟩⟩
]

@[expose] def rhombiSquareOn (a b : PointQ 3) : PeriodicTile 3 :=
  let offset := PointQ.rotateClockwise (b - a)
  { sides := 4, vertices := #[b, a, a + offset, b + offset] }

@[expose] def rhombiTriangleAt (vertexIndex : Nat) : PeriodicTile 3 :=
  let current := rhombiHexVertices.getD vertexIndex PointQ.zero
  let previous := rhombiHexVertices.getD ((vertexIndex + 5) % 6) PointQ.zero
  let next := rhombiHexVertices.getD ((vertexIndex + 1) % 6) PointQ.zero
  let previousOffset := PointQ.rotateClockwise (current - previous)
  let nextOffset := PointQ.rotateClockwise (next - current)
  { sides := 3,
    vertices := #[current, current + previousOffset, current + nextOffset] }

@[expose] def rhombitrihexagonalSpec : PeriodicSpec 3 where
  latticeU := ⟨⟨3, 1⟩, ⟨1, 1⟩⟩
  latticeV := ⟨⟨-3, -1⟩, ⟨1, 1⟩⟩
  cellTiles := #[
    { sides := 6, vertices := rhombiHexVertices },
    rhombiSquareOn (rhombiHexVertices.getD 0 PointQ.zero) (rhombiHexVertices.getD 1 PointQ.zero),
    rhombiSquareOn (rhombiHexVertices.getD 2 PointQ.zero) (rhombiHexVertices.getD 3 PointQ.zero),
    rhombiSquareOn (rhombiHexVertices.getD 4 PointQ.zero) (rhombiHexVertices.getD 5 PointQ.zero),
    rhombiTriangleAt 0,
    rhombiTriangleAt 1
  ]
  edgeLengthSq := ⟨4, 0⟩
  expectedInteriorDot
    | 3 => some ⟨2, 0⟩
    | 4 => some ⟨0, 0⟩
    | 6 => some ⟨-2, 0⟩
    | _ => none

theorem rhombitrihexagonal_cell_regular :
    rhombitrihexagonalSpec.cellTiles.toList.all rhombitrihexagonalSpec.tileIsRegular = true := by
  rfl

theorem rhombitrihexagonal_all_base_edges_match :
    rhombitrihexagonalSpec.allBaseEdgesMatchDistinct = true := by
  rfl

/-- Every edge of every tile in every cell `(i, j) ∈ ℤ × ℤ` of the infinite
3.4.6.4 rhombitrihexagonal tiling has a distinct reversed-edge partner. -/
theorem rhombitrihexagonal_infinite_lattice_edge_partners
    (i j : Int) (t : Nat) (ht : t < rhombitrihexagonalSpec.cellTiles.size)
    (e : Nat) (he : e < rhombitrihexagonalSpec.cellTiles[t]!.vertices.size) :
    ∃ (i' j' : Int) (t' e' : Nat),
      t' < rhombitrihexagonalSpec.cellTiles.size ∧
      e' < rhombitrihexagonalSpec.cellTiles[t']!.vertices.size ∧
      (i' ≠ i ∨ j' ≠ j ∨ t' ≠ t) ∧
      (rhombitrihexagonalSpec.tileAt i' j' t').vertices[e']! =
        (rhombitrihexagonalSpec.tileAt i j t).vertices[
          (e + 1) % rhombitrihexagonalSpec.cellTiles[t]!.vertices.size]! ∧
      (rhombitrihexagonalSpec.tileAt i' j' t').vertices[
          (e' + 1) % rhombitrihexagonalSpec.cellTiles[t']!.vertices.size]! =
        (rhombitrihexagonalSpec.tileAt i j t).vertices[e]! :=
  rhombitrihexagonalSpec.infinite_lattice_edge_partners
    rhombitrihexagonal_all_base_edges_match i j t ht e he

structure Point2 where
  x : Q3
  y : Q3
  deriving DecidableEq, Repr, Inhabited

namespace Point2

@[expose, inline] protected def beq (p q : Point2) : Bool :=
  p.x == q.x && p.y == q.y

instance : BEq Point2 := ⟨Point2.beq⟩

@[expose, inline] def add (p q : Point2) : Point2 :=
  ⟨p.x + q.x, p.y + q.y⟩

@[expose, inline] def sub (p q : Point2) : Point2 :=
  ⟨p.x - q.x, p.y - q.y⟩

@[expose, inline] def scale (p : Point2) (k : Int) : Point2 :=
  ⟨p.x.scale k, p.y.scale k⟩

@[expose, inline] def rotateClockwise (p : Point2) : Point2 :=
  ⟨p.y, -p.x⟩

@[expose, inline] def dotNumerator (p q : Point2) : Q3 :=
  Q3.productNumerator p.x q.x + Q3.productNumerator p.y q.y

@[expose, inline] def squaredLengthNumerator (p : Point2) : Q3 :=
  dotNumerator p p

instance : Add Point2 := ⟨add⟩
instance : Sub Point2 := ⟨sub⟩

end Point2

structure Tile where
  /-- Polygon side count and stable shape color index. -/
  sides : Nat
  vertices : Array Point2
  deriving Repr, BEq, Inhabited

def expectedInteriorDotNumerator (sides : Nat) : Option Q3 :=
  match sides with
  | 3 => some ⟨2, 0⟩
  | 4 => some ⟨0, 0⟩
  | 6 => some ⟨-2, 0⟩
  | _ => none

def tileIsRegular (tile : Tile) : Bool :=
  match expectedInteriorDotNumerator tile.sides with
  | none => false
  | some expectedDot =>
    0 < tile.sides &&
    tile.vertices.size == tile.sides &&
    (List.range tile.vertices.size).all (fun i =>
      let current := tile.vertices[i]!
      let next := tile.vertices[(i + 1) % tile.vertices.size]!
      let previous := tile.vertices[(i + tile.vertices.size - 1) %
        tile.vertices.size]!
      let edgeLength := (next - current).squaredLengthNumerator
      let interiorDot := (previous - current).dotNumerator (next - current)
      edgeLength == ⟨4, 0⟩ && interiorDot == expectedDot)

@[expose] def pointAt (points : Array Point2) (index : Nat) : Point2 :=
  points.getD index ⟨⟨0, 0⟩, ⟨0, 0⟩⟩

@[expose] def hexVertices : Array Point2 := #[
  ⟨⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 0⟩, ⟨0, 1⟩⟩,
  ⟨⟨-1, 0⟩, ⟨0, 1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 0⟩, ⟨0, -1⟩⟩,
  ⟨⟨1, 0⟩, ⟨0, -1⟩⟩
]

@[expose] def squareOn (a b : Point2) : Tile :=
  let offset := Point2.rotateClockwise (b - a)
  { sides := 4, vertices := #[b, a, a + offset, b + offset] }

@[expose] def triangleAt (vertexIndex : Nat) : Tile :=
  let current := pointAt hexVertices vertexIndex
  let previous := pointAt hexVertices ((vertexIndex + 5) % 6)
  let next := pointAt hexVertices ((vertexIndex + 1) % 6)
  let previousOffset := Point2.rotateClockwise (current - previous)
  let nextOffset := Point2.rotateClockwise (next - current)
  {
    sides := 3,
    vertices := #[current, current + previousOffset, current + nextOffset]
  }

/-- One lattice cell: one hexagon, three shared squares and two shared
triangles. Translates of this cell form the 3.4.6.4 rhombitrihexagonal
tiling. Edge length is one Q3 unit; callers scale the returned coordinates by
their tile size. -/
@[expose] def cellTiles : Array Tile := #[
  { sides := 6, vertices := hexVertices },
  squareOn (pointAt hexVertices 0) (pointAt hexVertices 1),
  squareOn (pointAt hexVertices 2) (pointAt hexVertices 3),
  squareOn (pointAt hexVertices 4) (pointAt hexVertices 5),
  triangleAt 0,
  triangleAt 1
]

theorem cell_shape_counts : cellTiles.map (fun tile => tile.sides) =
    #[6, 4, 4, 4, 3, 3] := by
  simp [cellTiles, hexVertices, squareOn, triangleAt]

theorem cell_vertex_counts : cellTiles.map (fun tile => tile.vertices.size) =
    #[6, 4, 4, 4, 3, 3] := by
  simp [cellTiles, hexVertices, squareOn, triangleAt]

theorem cell_nonempty : cellTiles.size = 6 := by
  decide

theorem all_cell_tiles_are_regular :
    cellTiles.all tileIsRegular = true := by
  simp [cellTiles, tileIsRegular, expectedInteriorDotNumerator, hexVertices,
    squareOn, triangleAt, pointAt] <;> decide

/-- Lattice steps between adjacent hexagons. -/
@[expose] def latticeU : Point2 :=
  ⟨⟨3, 1⟩, ⟨1, 1⟩⟩

@[expose] def latticeV : Point2 :=
  ⟨⟨-3, -1⟩, ⟨1, 1⟩⟩

@[expose, inline] def translateTile (offset : Point2) (tile : Tile) : Tile :=
  { tile with vertices := tile.vertices.map (fun point => point + offset) }

def reversedEdgeExists (patch : Array Tile) (a b : Point2) : Bool :=
  patch.any (fun tile =>
    (List.range tile.vertices.size).any (fun i =>
      tile.vertices[i]! == b &&
        tile.vertices[(i + 1) % tile.vertices.size]! == a))

def allBaseEdgesHavePartners (patch base : Array Tile) : Bool :=
  base.all (fun tile =>
    (List.range tile.vertices.size).all (fun i =>
      reversedEdgeExists patch tile.vertices[i]!
        tile.vertices[(i + 1) % tile.vertices.size]!))

/-- Exact tile copies for lattice rows/columns in the inclusive bounds. -/
def generateCells (minI maxI minJ maxJ : Int) : Array Tile := Id.run do
  let mut tiles := #[]
  if maxI < minI || maxJ < minJ then return tiles
  let countI := Int.toNat (maxI - minI) + 1
  let countJ := Int.toNat (maxJ - minJ) + 1
  for diJ in [0:countJ] do
    let j := minJ + Int.ofNat diJ
    for diI in [0:countI] do
      let i := minI + Int.ofNat diI
      let offset := latticeU.scale i + latticeV.scale j
      for tile in cellTiles do
        tiles := tiles.push (translateTile offset tile)
  return tiles

def nearbyPatch : Array Tile :=
  generateCells (-1) 1 (-1) 1

set_option maxHeartbeats 500_000 in
theorem base_edges_have_partners :
    allBaseEdgesHavePartners nearbyPatch cellTiles = true := by
  simp [allBaseEdgesHavePartners, reversedEdgeExists, nearbyPatch, generateCells,
    cellTiles, translateTile, latticeU, latticeV,
    hexVertices, squareOn, triangleAt, pointAt] <;> decide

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
