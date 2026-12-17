module

public import Tessella.Exact.Tilings.Periodic.Spec
public import Tessella.Exact.Brand.Marks.Plane

/-!
# Periodic Tilings mark: a snub square patch

Tiles of the snub square tiling {lit}`3².4.3.4` near the centre of one square, taken from the
exact lattice description {lit}`snubSquareSpec` over doubled {lit}`ℤ[√3]` coordinates. A tile is
kept when all of its vertices lie within a fixed squared distance of the square's centre.
-/

@[expose] public section

namespace Tessella.Exact.Marks.SnubSquare

open Tessella.Exact

/-- The centre of the axis-aligned square, in doubled coordinates. -/
def centre : PointQ 3 := p3 1 0 1 0

def distSq (v : PointQ 3) : QuadraticInt 3 := (v - centre).squaredLength

/-- Kept tiles lie within this squared distance of {name}`centre`, in doubled units. -/
def keepRadiusSq : QuadraticInt 3 := q3 20 0

/-- The four corners of the central square, whose vertex stars lie wholly in the patch. -/
def innerRadiusSq : QuadraticInt 3 := q3 2 0

def candidates : List (Polygon 3) :=
  (List.range 7).flatMap fun (i : Nat) => (List.range 7).flatMap fun (j : Nat) =>
    let offset := snubSquareSpec.cellOffset (Int.ofNat i - 3) (Int.ofNat j - 3)
    snubSquareSpec.cellTiles.toList.map fun t => t.vertices.toList.map (· + offset)

def within (radiusSq : QuadraticInt 3) (v : PointQ 3) : Bool := nonpos (distSq v - radiusSq)

def tiles : List (Polygon 3) :=
  candidates.filter (·.all (within keepRadiusSq)) |>.map orientCCW

def vertices : List (PointQ 3) :=
  tiles.flatMap id |>.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) []

def interiorVertices : List (PointQ 3) := vertices.filter (within innerRadiusSq)

/-- The angle at {lean}`v` in units of 30°: two per triangle corner, three per square corner. -/
def angleAt (v : PointQ 3) : Nat :=
  (tiles.filter (·.contains v)).foldl
    (fun total t => total + if t.length == 3 then 2 else 3) 0

/-- A quarter turn about {name}`centre`. -/
def rotate (v : PointQ 3) : PointQ 3 := ⟨q3 2 0 - v.y, v.x⟩

/-- The central square, its four triangles, four tilted squares and four outer triangles. -/
theorem tile_counts :
    tiles.length = 13 ∧ (tiles.filter (·.length == 4)).length = 5 ∧
      interiorVertices.length = 4 := by
  decide +kernel

theorem tiles_convex : tiles.all convexCCW = true := by decide +kernel

theorem interiors_disjoint : pairwiseSeparated tiles = true := by decide +kernel

/-- At each interior vertex, three triangles and two squares close up to a full turn. -/
theorem vertices_close :
    interiorVertices.all (fun v =>
      let around := tiles.filter (·.contains v)
      (around.filter (·.length == 3)).length == 3 &&
        (around.filter (·.length == 4)).length == 2 && angleAt v == 12) = true := by
  decide +kernel

theorem quarter_turn_symmetry : invariantUnder rotate tiles = true := by decide +kernel

end Tessella.Exact.Marks.SnubSquare
