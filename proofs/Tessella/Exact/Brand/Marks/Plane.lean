module

public import Tessella.Exact.Tilings.Periodic.Cover

/-!
# Exact plane certificates for the series and book marks

Polygons are vertex lists over `ℤ[√d]`. Two certificates are checked by kernel evaluation:

- {lit}`convexCCW`: every turn along the boundary is a strict left turn.
- {lit}`pairwiseSeparated`: every pair of polygons is split by a line
  through an edge of one of them, with the other polygon in the closed outer half-plane.

For counter-clockwise convex polygons the second certificate means the interiors are disjoint,
and it is also complete: two such polygons with disjoint interiors always have a separating
line along one of their edges. Positive rescaling of either axis keeps every sign used here,
so a mark may store scaled coordinates.
-/

@[expose] public section

namespace Tessella.Exact.Marks

open Tessella.Exact

abbrev Polygon (d : Int) := List (PointQ d)

/-- {lit}`z ≤ 0` exactly, for {lit}`d > 0`. -/
def nonpos {d : Int} (z : QuadraticInt d) : Bool := QuadraticInt.isNonneg (-z)

/-- Oriented area of the triangle {lit}`a b c`, doubled. Positive for a left turn. -/
def turn {d : Int} (a b c : PointQ d) : QuadraticInt d := (b - a).cross (c - a)

def edgesOf {d : Int} (polygon : Polygon d) : List (PointQ d × PointQ d) :=
  match polygon with
  | [] => []
  | first :: _ => polygon.zip (polygon.drop 1 ++ [first])

def cornersOf {d : Int} (polygon : Polygon d) : List (PointQ d × PointQ d × PointQ d) :=
  let edges := edgesOf polygon
  (edges.zip (edges.drop 1 ++ edges.take 1)).map fun ((a, b), (_, c)) => (a, b, c)

/-- Reverse a polygon whose first corner turns right, so convex polygons become
counter-clockwise. -/
def orientCCW {d : Int} (polygon : Polygon d) : Polygon d :=
  match polygon with
  | a :: b :: c :: _ => if (turn a b c).isPos then polygon else polygon.reverse
  | _ => polygon

def convexCCW {d : Int} (polygon : Polygon d) : Bool :=
  decide (3 ≤ polygon.length) && (cornersOf polygon).all fun (a, b, c) => (turn a b c).isPos

/-- Some edge of {lean}`polygon` has all of {lean}`other` on or to the right of it. -/
def edgeSeparates {d : Int} (polygon other : Polygon d) : Bool :=
  (edgesOf polygon).any fun (a, b) => other.all fun v => nonpos (turn a b v)

def separated {d : Int} (p q : Polygon d) : Bool :=
  edgeSeparates p q || edgeSeparates q p

def pairwiseSeparated {d : Int} : List (Polygon d) → Bool
  | [] => true
  | p :: rest => rest.all (separated p) && pairwiseSeparated rest

/-- Same vertex set, for polygons without repeated vertices. -/
def sameVertices {α : Type} [BEq α] (p q : List α) : Bool :=
  p.length == q.length && p.all (q.contains ·)

/-- {lean}`motion` carries every polygon onto a polygon of the set. -/
def invariantUnder {α : Type} [BEq α] (motion : α → α) (polygons : List (List α)) : Bool :=
  polygons.all fun p => polygons.any (sameVertices (p.map motion))

end Tessella.Exact.Marks
