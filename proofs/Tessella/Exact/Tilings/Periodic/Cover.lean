module

public import Tessella.Exact.Tilings.Periodic.Lattice

/-!
# Exact half-plane certificates for periodic tilings

This module contains executable predicates over `ℤ[√d]`. Their geometric
soundness is proved in the Mathlib-dependent `TessellaProofs.Periodic.Cover`
module.
-/

public section

namespace Tessella.Exact

/-- A directed line, whose closed left half-plane is the corresponding
polygon constraint. -/
abbrev HalfPlane (d : Int) := PointQ d × PointQ d

namespace PointQ

/-- The oriented determinant of two exact vectors. -/
@[expose, inline] def cross {d : Int} (p q : PointQ d) : QuadraticInt d :=
  p.x * q.y - p.y * q.x

end PointQ

namespace QuadraticInt

/-- Exact nonnegativity test for `a + b√d`, assuming {lean}`d ≥ 0`. -/
@[expose] def isNonneg {d : Int} (x : QuadraticInt d) : Bool :=
  (decide (0 ≤ x.a) && decide (0 ≤ x.b)) ||
  (decide (0 ≤ x.a) && decide (d * x.b * x.b ≤ x.a * x.a)) ||
  (decide (0 ≤ x.b) && decide (x.a * x.a ≤ d * x.b * x.b))

/-- Exact strict positivity test for `a + b√d`, assuming {lean}`d > 0`. -/
@[expose] def isPos {d : Int} (x : QuadraticInt d) : Bool :=
  (decide (0 < x.a) && decide (0 ≤ x.b)) ||
  (decide (0 ≤ x.a) && decide (0 < x.b)) ||
  (decide (0 < x.a) && decide (d * x.b * x.b < x.a * x.a)) ||
  (decide (0 < x.b) && decide (x.a * x.a < d * x.b * x.b))

end QuadraticInt

namespace HalfPlane

/-- Reverse a directed line to represent its opposite closed half-plane. -/
@[expose, inline] def reverse {d : Int} (line : HalfPlane d) : HalfPlane d :=
  (line.2, line.1)

/-- Translate a directed line by an exact point. -/
@[expose, inline] def translate {d : Int} (offset : PointQ d)
    (line : HalfPlane d) : HalfPlane d :=
  (line.1 + offset, line.2 + offset)

/-- Signed area determinant relative to a directed line. -/
@[expose, inline] def side {d : Int} (line : HalfPlane d)
    (point : PointQ d) : QuadraticInt d :=
  (line.2 - line.1).cross (point - line.1)

/-- Test whether two directed half-planes imply a target half-plane using an
exact two-dimensional Farkas certificate. -/
@[expose] def implied {d : Int} (context : List (HalfPlane d))
    (target : HalfPlane d) : Bool :=
  context.any fun h1 => context.any fun h2 =>
    let n1 := h1.2 - h1.1
    let n2 := h2.2 - h2.1
    let ne := target.2 - target.1
    let mu0 := n1.cross n2
    let mu2 := n1.cross ne
    mu0.isPos &&
      (ne.cross n2).isNonneg &&
      mu2.isNonneg &&
      (mu0 * target.side h1.1 - mu2 * h2.side h1.1).isNonneg

end HalfPlane

namespace PeriodicTile

/-- Directed edges of a cyclic vertex list. -/
@[expose] def edges {d : Int} (tile : PeriodicTile d) :
    List (HalfPlane d) :=
  let vertices := tile.vertices.toList
  (List.range vertices.length).map fun i =>
    (vertices[i]!, vertices[(i + 1) % vertices.length]!)

end PeriodicTile

namespace PeriodicSpec

variable {d : Int}

/-- The same periodic cell with its two lattice basis vectors exchanged. -/
@[expose] def swapBasis (spec : PeriodicSpec d) : PeriodicSpec d :=
  { spec with latticeU := spec.latticeV, latticeV := spec.latticeU }

/-- The directed edges of a tile translated into lattice cell {lean}`(i, j)`. -/
@[expose] def tileEdges (spec : PeriodicSpec d) (tile : Nat)
    (i j : Int) : List (HalfPlane d) :=
  (PeriodicTile.edges spec.cellTiles[tile]!).map
    (HalfPlane.translate (spec.cellOffset i j))

/-- Directed edges of the closed fundamental parallelogram in positive
orientation. -/
@[expose] def cellEdges (spec : PeriodicSpec d) : List (HalfPlane d) :=
  let origin : PointQ d := PointQ.zero
  let u := spec.latticeU
  let v := spec.latticeV
  [(origin, u), (u, u + v), (u + v, v), (v, origin)]

/-- A finite binary subdivision certificate. Each split uses one directed
tile edge; its two branches cover the two closed half-planes. -/
inductive CoverTree where
  | leaf (tile : Nat) (i j : Int)
  | split (tile : Nat) (i j : Int) (edge : Nat)
      (left right : CoverTree)
  deriving DecidableEq, Repr

/-- Check a subdivision certificate: every leaf region implies all edge
constraints of its claimed translated tile. -/
@[expose] def checkCover (spec : PeriodicSpec d) :
    CoverTree → List (HalfPlane d) → Bool
  | .leaf tile i j, context =>
      decide (tile < spec.cellTiles.size) &&
        (spec.tileEdges tile i j).all (HalfPlane.implied context)
  | .split tile i j edge left right, context =>
      let line := (spec.tileEdges tile i j)[edge]!
      checkCover spec left (line :: context) &&
        checkCover spec right (line.reverse :: context)

/-- Check that one base tile and a nearby translate can be separated by one
of the base tile's supporting lines. -/
@[expose] def separated (spec : PeriodicSpec d) (first second : Nat)
    (di dj : Int) : Bool :=
  (PeriodicTile.edges spec.cellTiles[first]!).any fun edge =>
    (edge.2 - edge.1).squaredLength.isPos &&
      (HalfPlane.implied (spec.tileEdges second di dj)
        edge.reverse)

/-- Check all distinct ordered tile pairs for the {lit}`3 × 3` neighborhood. -/
@[expose] def windowSeparated (spec : PeriodicSpec d) : Bool :=
  (List.range spec.cellTiles.size).all fun first =>
    (List.range spec.cellTiles.size).all fun second =>
      ([-1, 0, 1] : List Int).all fun di =>
        ([-1, 0, 1] : List Int).all fun dj =>
          (first == second && di == 0 && dj == 0) ||
            spec.separated first second di dj ||
            spec.separated second first (-di) (-dj)

/-- Check bounds on the base tiles' two lattice coordinates. The supplied
points give the claimed lower and upper support lines. -/
@[expose] def stripBounded (spec : PeriodicSpec d)
    (aLo aHi bLo bHi : PointQ d) : Bool :=
  let u := spec.latticeU
  let v := spec.latticeV
  let det := u.cross v
  det.isPos &&
    (det + det - (aHi - aLo).cross v).isPos &&
    (det + det - u.cross (bHi - bLo)).isPos &&
    (List.range spec.cellTiles.size).all fun tile =>
      let edges := PeriodicTile.edges spec.cellTiles[tile]!
      HalfPlane.implied edges (aLo, aLo - v) &&
        HalfPlane.implied edges (aHi, aHi + v) &&
        HalfPlane.implied edges (bLo, bLo + u) &&
        HalfPlane.implied edges (bHi, bHi - u)

/-- Check that each tile is a strictly convex counterclockwise polygon. -/
@[expose] def convexCCW (spec : PeriodicSpec d) : Bool :=
  spec.cellTiles.toList.all fun tile =>
    let vertices := tile.vertices.toList
    decide (3 ≤ vertices.length) &&
      ((PeriodicTile.edges tile).zipIdx.all fun (edge, i) =>
      (List.range vertices.length).all fun j =>
        if j == i || j == (i + 1) % vertices.length then
          edge.side vertices[j]! == QuadraticInt.zero
        else
          (edge.side vertices[j]!).isPos)

end PeriodicSpec

end Tessella.Exact
