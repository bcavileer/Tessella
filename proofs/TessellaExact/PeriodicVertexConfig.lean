module

public import TessellaExact.PeriodicTilings
public import TessellaExact.Rhombitrihexagonal

/-!
# Exact cyclic vertex-fan certificates

Two independent integer coefficient rows recover a lattice cell by Cramer's
rule. Enumerating one candidate per base corner therefore needs no arbitrary
neighborhood radius. Completeness is proved in the companion complex module.
-/

public section

namespace TessellaExact.PeriodicSpec

variable {d : Int}

structure Corner where
  i : Int
  j : Int
  tile : Nat
  vertex : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Two coefficient rows of a point in `ℤ[√d]²`. -/
abbrev CoordinateAxes := Fin 4 × Fin 4

@[expose] def pointCoefficient (p : PointQ d) (k : Fin 4) : Int :=
  match k.val with
  | 0 => p.x.a
  | 1 => p.x.b
  | 2 => p.y.a
  | _ => p.y.b

@[expose] def coordinateDet (spec : PeriodicSpec d) (axes : CoordinateAxes) : Int :=
  pointCoefficient spec.latticeU axes.1 * pointCoefficient spec.latticeV axes.2 -
    pointCoefficient spec.latticeV axes.1 * pointCoefficient spec.latticeU axes.2

@[expose] def candidateCell (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (target source : PointQ d) : Int × Int :=
  let x := pointCoefficient target axes.1 - pointCoefficient source axes.1
  let y := pointCoefficient target axes.2 - pointCoefficient source axes.2
  let det := spec.coordinateDet axes
  ((x * pointCoefficient spec.latticeV axes.2 -
      y * pointCoefficient spec.latticeV axes.1) / det,
    (pointCoefficient spec.latticeU axes.1 * y -
      pointCoefficient spec.latticeU axes.2 * x) / det)

@[expose] def cornerPoint (spec : PeriodicSpec d) (c : Corner) : PointQ d :=
  spec.cellTiles[c.tile]!.vertices[c.vertex]! + spec.cellOffset c.i c.j

@[expose] def outgoing (spec : PeriodicSpec d) (c : Corner) : PointQ d :=
  let vertices := spec.cellTiles[c.tile]!.vertices
  vertices[(c.vertex + 1) % vertices.size]! - vertices[c.vertex]!

@[expose] def incoming (spec : PeriodicSpec d) (c : Corner) : PointQ d :=
  let vertices := spec.cellTiles[c.tile]!.vertices
  vertices[(c.vertex + vertices.size - 1) % vertices.size]! - vertices[c.vertex]!

@[expose] def cornerCross (spec : PeriodicSpec d) (c : Corner) : QuadraticInt d :=
  (spec.outgoing c).cross (spec.incoming c)

@[expose] def incidentCorners (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (target : PointQ d) : List Corner :=
  ((List.range spec.cellTiles.size).flatMap fun t =>
    (List.range spec.cellTiles[t]!.vertices.size).map fun e =>
      let ij := spec.candidateCell axes target spec.cellTiles[t]!.vertices[e]!
      Corner.mk ij.1 ij.2 t e).filter fun c => spec.cornerPoint c == target

@[expose] def walkFan (spec : PeriodicSpec d) (corners : List Corner) :
    Nat → Corner → List Corner
  | 0, _ => []
  | n + 1, c =>
    c :: match corners.find? (fun next => spec.incoming c == spec.outgoing next) with
      | none => []
      | some next => spec.walkFan corners n next

@[expose] def orderedFan (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (target : PointQ d) : List Corner :=
  let corners := spec.incidentCorners axes target
  match corners with
  | [] => []
  | first :: _ => spec.walkFan corners corners.length first

@[expose] def cyclicSides (sides expected : List Nat) : Bool :=
  (List.range expected.length).any fun k =>
    sides == expected.drop k ++ expected.take k ||
      sides == expected.reverse.drop k ++ expected.reverse.take k

@[expose] def upperRay (spec : PeriodicSpec d) (c : Corner) : Bool :=
  (spec.outgoing c).y.isNonneg

@[expose] def rayHalfPlaneCheck (spec : PeriodicSpec d) (c : Corner) : Bool :=
  spec.upperRay c || (-(spec.outgoing c).y).isPos

/-- Exactly one lower-to-upper crossing rules out a multiple-winding star
cycle despite positive adjacent turns. -/
@[expose] def fanWraps (spec : PeriodicSpec d) (fan : List Corner) : Nat :=
  (List.range fan.length).countP fun k =>
    !spec.upperRay fan[k]! && spec.upperRay fan[(k + 1) % fan.length]!

/-- In a CCW fan the current corner's incoming ray is the next corner's
outgoing ray. Permutation checks exclude short repeated cycles and omissions. -/
@[expose] def vertexFanCheck (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (target : PointQ d) (expected : List Nat) : Bool :=
  let corners := spec.incidentCorners axes target
  let fan := spec.orderedFan axes target
  !fan.isEmpty &&
    decide fan.Nodup &&
    decide (fan.Perm corners) &&
    cyclicSides (fan.map fun c => spec.cellTiles[c.tile]!.sides) expected &&
    spec.fanWraps fan == 1 &&
    (List.range fan.length).all fun k =>
      (spec.cornerCross fan[k]!).isPos &&
        spec.rayHalfPlaneCheck fan[k]! &&
        spec.incoming fan[k]! == spec.outgoing fan[(k + 1) % fan.length]!

@[expose] def allVertexFans (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (expected : List Nat) : Bool :=
  spec.coordinateDet axes != 0 &&
    (List.range spec.cellTiles.size).all fun t =>
      (List.range spec.cellTiles[t]!.vertices.size).all fun e =>
        spec.vertexFanCheck axes spec.cellTiles[t]!.vertices[e]! expected

end TessellaExact.PeriodicSpec

namespace TessellaExact

set_option maxRecDepth 4000

theorem square_vertex_fan_check :
    squareSpec.allVertexFans (0, 2) [4, 4, 4, 4] = true := by decide

theorem truncatedSquare_vertex_fan_check :
    truncatedSquareSpec.allVertexFans (0, 2) [4, 8, 8] = true := by decide

theorem triangular_vertex_fan_check :
    triangularSpec.allVertexFans (0, 3) [3, 3, 3, 3, 3, 3] = true := by decide

theorem hexagonal_vertex_fan_check :
    hexagonalSpec.allVertexFans (0, 3) [6, 6, 6] = true := by decide

theorem trihexagonal_vertex_fan_check :
    trihexagonalSpec.allVertexFans (0, 3) [3, 6, 3, 6] = true := by decide

theorem elongatedTriangular_vertex_fan_check :
    elongatedTriangularSpec.allVertexFans (0, 2) [3, 3, 3, 4, 4] = true := by decide

theorem truncatedHexagonal_vertex_fan_check :
    truncatedHexagonalSpec.allVertexFans (0, 2) [3, 12, 12] = true := by decide

theorem snubSquare_vertex_fan_check :
    snubSquareSpec.allVertexFans (0, 2) [3, 3, 4, 3, 4] = true := by decide

theorem snubHexagonal_vertex_fan_check :
    snubHexagonalSpec.allVertexFans (0, 3) [3, 3, 3, 3, 6] = true := by decide

theorem rhombitrihexagonal_vertex_fan_check :
    rhombitrihexagonalSpec.allVertexFans (0, 2) [3, 4, 6, 4] = true := by decide

theorem truncatedTrihexagonal_vertex_fan_check :
    truncatedTrihexagonalSpec.allVertexFans (0, 3) [4, 6, 12] = true := by decide

theorem elongatedTriangular_rejects_snubSquare_fan :
    elongatedTriangularSpec.allVertexFans (0, 2) [3, 3, 4, 3, 4] = false := by decide

theorem snubSquare_rejects_elongatedTriangular_fan :
    snubSquareSpec.allVertexFans (0, 2) [3, 3, 3, 4, 4] = false := by decide

end TessellaExact
