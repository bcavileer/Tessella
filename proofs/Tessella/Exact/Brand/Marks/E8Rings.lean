module

public import Tessella.Exact.Lattices.E8.Coxeter

/-!
# E8 & Exceptional Symmetry mark: the Coxeter rings

The Coxeter element of {lit}`E8` has order thirty on the roots. Its orbits split the 240
roots into eight rings of thirty; projected to the Coxeter plane, each ring is a regular
thirty-gon, and together they give the familiar eight concentric rings. The kernel checks the
split exactly on the doubled integer coordinates. Only the final projection is floating point.
-/

@[expose] public section

namespace Tessella.Exact.Marks.E8Rings

open Tessella.Exact.E8

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

/-- The thirty images of {lean}`root` under powers of the Coxeter element. -/
def orbit (root : Root) : List Root := (List.range 30).map (iterateCoxeter root)

/-- One root from each ring. -/
def representatives : List Root :=
  [[-2, -2, 0, 0, 0, 0, 0, 0],
   [-2, 0, -2, 0, 0, 0, 0, 0],
   [-2, 0, 0, -2, 0, 0, 0, 0],
   [-2, 0, 0, 0, 0, 0, 0, -2],
   [-2, 0, 0, 0, 0, 0, 2, 0],
   [0, -2, 0, 0, 0, 0, 0, -2],
   [0, -2, 0, 0, 2, 0, 0, 0],
   [0, -2, 0, 2, 0, 0, 0, 0]]

def rings : List (List Root) := representatives.map orbit

/-- Each ring returns to its start after thirty steps and visits thirty distinct roots. -/
theorem rings_close :
    rings.length = 8 ∧ representatives.all (fun r => iterateCoxeter r 30 == r) = true ∧
      rings.all (fun ring => ring.Nodup) = true := by
  decide +kernel

/-- Together the eight rings hold every root exactly once. -/
theorem rings_partition_roots : rings.flatten.Perm roots := by decide +kernel

end Tessella.Exact.Marks.E8Rings
