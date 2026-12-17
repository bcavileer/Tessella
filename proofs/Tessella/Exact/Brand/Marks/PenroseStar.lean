module

public import Tessella.Exact.Tilings.Penrose.P3
public import Tessella.Exact.Brand.Marks.Plane

/-!
# Aperiodic Order mark: a Penrose sun

The patch is read from the exact P3 Robinson subdivision rather than drawn by hand. One
subdivision of the ten-triangle seed puts five thick rhombs around the origin. The mark keeps
those five, together with the five thin rhombs that fill the notches between them. Every
tile is a whole rhomb after seam merging. Mirror-image halves give clockwise vertex
order, so each tile is reoriented before the convexity and overlap checks.
-/

@[expose] public section

namespace Tessella.Exact.Marks.PenroseStar

open Tessella.Exact Tessella.Exact.P3

def patch : List Tile := (mergeHalvesSpec (generateHalves 1 1)).toList

def sun : List Tile := patch.filter (·.vertices.contains Zeta10.zero)

def sunVertices : List Zeta10 := sun.flatMap (·.vertices.toList)

/-- Whole tiles away from the origin that share at least two vertices with the sun. -/
def notchTiles : List Tile :=
  patch.filter fun t =>
    !(t.vertices.contains Zeta10.zero) && t.vertices.size == 4 &&
      decide (2 ≤ (t.vertices.toList.filter (sunVertices.contains ·)).length)

def tiles : List Tile := sun ++ notchTiles

def polygons : List (List Zeta10) := tiles.map (·.vertices.toList)

/-- Complex conjugation in {lit}`ℤ[ζ₁₀]`. -/
def conj (z : Zeta10) : Zeta10 := ⟨z.c0 + z.c1, -z.c1, z.c1 - z.c3, -z.c1 - z.c2⟩

/-- Squared length as an element of {lit}`ℤ[ζ₁₀]`. -/
def norm (z : Zeta10) : Zeta10 := z * conj z

def rotate (z : Zeta10) : Zeta10 := Zeta10.pow Zeta10.zeta 2 * z

/-- Four for the real part and {lit}`2 / sin 36°` for the imaginary part, in `ℤ[√5]`. -/
def toPlane (z : Zeta10) : PointQ 5 :=
  ⟨⟨4 * z.c0 + z.c1 - z.c2 + z.c3, z.c1 + z.c2 - z.c3⟩,
    ⟨2 * z.c1 + z.c2 + z.c3, z.c2 + z.c3⟩⟩

def planePolygons : List (Polygon 5) := polygons.map fun p => orientCCW (p.map toPlane)

/-- Opposite sides are equal vectors and adjacent sides have the same length. -/
def rhombus (p : List Zeta10) : Bool :=
  match p with
  | [a, b, c, d] => b - a == c - d && norm (b - a) == norm (d - a)
  | _ => false

def edgeNorm : Zeta10 :=
  match polygons.head? with
  | some (a :: b :: _) => norm (b - a)
  | _ => Zeta10.zero

theorem tile_kinds :
    sun.length = 5 ∧ sun.all (·.kind == .gnomon) = true ∧
      notchTiles.length = 5 ∧ notchTiles.all (·.kind == .acute) = true := by
  decide +kernel

/-- Every tile is a rhombus, and all tiles have the same side length. -/
theorem equal_rhombs :
    polygons.all rhombus = true ∧
      polygons.all (fun p => match p with
        | a :: b :: _ => norm (b - a) == edgeNorm
        | _ => false) = true := by
  decide +kernel

theorem tiles_convex : planePolygons.all convexCCW = true := by decide +kernel

theorem interiors_disjoint : pairwiseSeparated planePolygons = true := by decide +kernel

/-- The patch is carried onto itself by the 72° rotation and by the reflection. -/
theorem dihedral_symmetry :
    invariantUnder rotate polygons = true ∧ invariantUnder conj polygons = true := by
  decide +kernel

end Tessella.Exact.Marks.PenroseStar
