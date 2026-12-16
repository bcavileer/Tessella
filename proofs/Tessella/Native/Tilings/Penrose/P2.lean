module

public import Tessella.Exact.Tilings.Penrose.P2
public import Tessella.Native.FloatUtil
public import Tessella.Native.Algebra.Zeta10


/-!
# Tessella.Native.Tilings.Penrose.P2

* **Assurance tier:** Runtime / native boundary (Mathlib-free, allows {name}`Float`).
* **Proof boundary:** Host-facing {name}`Float` conversion, viewport guards, or C export; exact mathematical properties are proved in {lit}`Tessella.Proofs`.
-/

public section

namespace Tessella.Native.P2

open Tessella.Exact Tessella.Exact.P2 Tessella.Native

/-- Test a half's float bounding box against a pruning box. -/
@[expose, inline] def intersectsBox (half : ExactHalf) (box : FloatBox) : Bool :=
  let aX := Tessella.Native.Zeta10.toFloatRe half.a
  let aY := Tessella.Native.Zeta10.toFloatIm half.a
  let bX := Tessella.Native.Zeta10.toFloatRe half.b
  let bY := Tessella.Native.Zeta10.toFloatIm half.b
  let cX := Tessella.Native.Zeta10.toFloatRe half.c
  let cY := Tessella.Native.Zeta10.toFloatIm half.c
  !(max (max aX bX) cX < box.minX ||
    box.maxX < min (min aX bX) cX ||
    max (max aY bY) cY < box.minY ||
    box.maxY < min (min aY bY) cY)

/-- Production-shaped P2 subdivision with pruning after every split. -/
@[expose] def subdividePruned (halves : List ExactHalf) (box : FloatBox) : List ExactHalf :=
  (subdivide halves).filter (fun half => intersectsBox half box)

/-- Generate a finite P2 half patch against a retained padded box. -/
@[expose] def generateHalvesPruned
    (radius : Int) (depth : Nat) (box : FloatBox) : List ExactHalf :=
  match depth with
  | 0 => initialWheel radius
  | n + 1 => subdividePruned (generateHalvesPruned radius n box) box

/-- Flatten exact P2 tiles into `[kind, vertexCount, x, y, ...]` Float records.
{lit}`kind` is {lean}`0` for a kite and {lean}`1` for a dart. Exact coordinates are mapped into
host space as {lit}`scale * rotation * z`; this Float conversion is the only place
scale and rotation enter. -/
@[expose] def tilesToFloats (tiles : Array Tile)
    (scale : Float := 1.0) (rotation : Float := 0.0) : Array Float := Id.run do
  let cosine := Float.cos rotation
  let sine := Float.sin rotation
  let mut result := #[]
  for tile in tiles do
    result := result.push (floatOfNat tile.kind.toNat)
    result := result.push (floatOfNat tile.vertices.size)
    for vertex in tile.vertices do
      let re := Tessella.Native.Zeta10.toFloatRe vertex
      let im := Tessella.Native.Zeta10.toFloatIm vertex
      result := result.push (scale * (cosine * re - sine * im))
      result := result.push (scale * (sine * re + cosine * im))
  return result

/-- The bounded exact P2 host payload for the first prototype. -/
@[expose] def generateFloats (radius : Int) (depth : Nat) : Array Float :=
  tilesToFloats (generateTiles radius depth)

/-- Exact P2 output after production-shaped per-level pruning. The pruning box
is in exact (unit-radius) coordinates; {name}`scale` and {name}`rotation` map the output to
host space. -/
@[expose] def generateFloatsPruned
    (radius : Int) (depth : Nat) (box : FloatBox)
    (scale : Float := 1.0) (rotation : Float := 0.0) : Array Float :=
  tilesToFloats (mergeHalves (generateHalvesPruned radius depth box)) scale rotation

/-- Pruned generation from a rotated wheel. The pruning box is in host space,
so no rotation is applied to it. -/
@[expose] def generateHalvesPrunedRotated
    (k : Nat) (radius : Int) (depth : Nat) (box : FloatBox) : List ExactHalf :=
  match depth with
  | 0 => rotatedWheel k radius
  | n + 1 => subdividePruned (generateHalvesPrunedRotated k radius n box) box

/-- Pruning only drops halves: everything retained is a half of the unpruned,
rotated generation. -/
theorem generateHalvesPrunedRotated_subset (k : Nat) (radius : Int) (depth : Nat)
    (box : FloatBox) :
    ∀ x, x ∈ generateHalvesPrunedRotated k radius depth box →
      x ∈ generateHalvesRotated k radius depth := by
  induction depth with
  | zero => intro x hx; exact hx
  | succ n ih =>
      intro x hx
      simp only [generateHalvesPrunedRotated, subdividePruned, List.mem_filter] at hx
      exact subdivide_mono ih x hx.1

end Tessella.Native.P2
