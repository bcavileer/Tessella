module

public import Tessella.Exact.Algebra.Zeta8
public import Tessella.Exact.Brand.Marks.Plane

/-!
# Geometry series mark: an eightfold rosette

The first ring of an Ammann–Beenker star: eight 45° rhombs meet at the centre, and a square
fills each of the eight notches between them. Vertices are exact elements of {lit}`ℤ[ζ₈]`.
For the orientation tests, each vertex is rewritten as twice its real and imaginary parts,
which lie in `ℤ[√2]`.
-/

@[expose] public section

namespace Tessella.Exact.Marks.Rosette

open Tessella.Exact

/-- The eighth roots of unity `ζ₈ᵏ`. -/
def unit (k : Nat) : Zeta8 := Zeta8.pow Zeta8.zeta (k % 8)

def units : List Zeta8 := (List.range 8).map unit

/-- Rhomb {lit}`k` has its 45° corner at the centre, between `ζ₈ᵏ` and `ζ₈ᵏ⁺¹`. -/
def rhomb (k : Nat) : List Zeta8 :=
  [Zeta8.zero, unit k, unit k + unit (k + 1), unit (k + 1)]

/-- The square in the notch at `ζ₈ᵏ⁺¹`, with sides along `ζ₈ᵏ` and `ζ₈ᵏ⁺²`. -/
def square (k : Nat) : List Zeta8 :=
  let notch := unit (k + 1)
  [notch, notch + unit k, notch + unit k + unit (k + 2), notch + unit (k + 2)]

def rhombs : List (List Zeta8) := (List.range 8).map rhomb

def squares : List (List Zeta8) := (List.range 8).map square

def tiles : List (List Zeta8) := rhombs ++ squares

/-- Twice the real and imaginary parts, in `ℤ[√2]`. -/
def toPlane (z : Zeta8) : PointQ 2 :=
  ⟨⟨2 * z.c0, z.c1 - z.c3⟩, ⟨2 * z.c2, z.c1 + z.c3⟩⟩

def planeTiles : List (Polygon 2) := tiles.map (·.map toPlane)

def edgeVectors (tile : List Zeta8) : List Zeta8 :=
  (List.range tile.length).map fun i =>
    (tile.getD ((i + 1) % tile.length) default) - tile.getD i default

/-- Complex conjugation, the reflection in the real axis. -/
def conj (z : Zeta8) : Zeta8 := ⟨z.c0, -z.c3, -z.c2, -z.c1⟩

def rotate (z : Zeta8) : Zeta8 := Zeta8.zeta * z

theorem tile_count : rhombs.length = 8 ∧ squares.length = 8 := by decide

/-- Every edge of every tile is a unit vector `ζ₈ʲ`. -/
theorem unit_edges : tiles.all (fun t => (edgeVectors t).all (units.contains ·)) = true := by
  decide +kernel

/-- Every tile is a strictly convex, counter-clockwise polygon. -/
theorem tiles_convex : planeTiles.all convexCCW = true := by decide +kernel

/-- No two tiles overlap: each pair is split by a line along one of their edges. -/
theorem interiors_disjoint : pairwiseSeparated planeTiles = true := by decide +kernel

/-- The rosette is carried onto itself by the 45° rotation and by the reflection: {lit}`D₈`. -/
theorem dihedral_symmetry :
    invariantUnder rotate tiles = true ∧ invariantUnder conj tiles = true := by
  decide +kernel

end Tessella.Exact.Marks.Rosette
