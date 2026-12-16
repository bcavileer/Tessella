module

public import Tessella.Exact.Tilings.Penrose.P3
public import Tessella.Native.FloatUtil
public import Tessella.Native.Tilings.Penrose.P2
public import Tessella.Native.Algebra.Zeta10


/-!
# Tessella.Native.Tilings.Penrose.P3

* **Assurance tier:** Runtime / native boundary (Mathlib-free, allows {name}`Float`).
* **Proof boundary:** Host-facing {name}`Float` conversion, viewport guards, or C export; exact mathematical properties are proved in {lit}`Tessella.Proofs`.
-/

public section

namespace Tessella.Native.P3

open Tessella.Exact Tessella.Exact.P3 Tessella.Native

/-- Small trigonometric constants for the {lit}`-π/10` shifted P3 Float boundary.
For `z = c0 + c1·ζ + c2·ζ² + c3·ζ³`, `z · exp(-iπ/10)` has basis angles
`-π/10, π/10, 3π/10, π/2`. -/
@[noinline] def cosPiOverTen : Float :=
  Float.cos (3.141592653589793 / 10.0)

@[noinline] def cosThreePiOverTen : Float :=
  Float.cos (3.0 * 3.141592653589793 / 10.0)

@[noinline] def sinPiOverTen : Float :=
  Float.sin (3.141592653589793 / 10.0)

@[noinline] def sinThreePiOverTen : Float :=
  Float.sin (3.0 * 3.141592653589793 / 10.0)

@[inline] def toFloatReShifted (x : Tessella.Exact.Zeta10) : Float :=
  if Tessella.Native.Zeta10.smallForFloat x then
    (floatOfInt x.c0 + floatOfInt x.c1) * cosPiOverTen +
      floatOfInt x.c2 * cosThreePiOverTen
  else
    Tessella.Native.Zeta10.fixedToFloat ((x.c0 + x.c1) * Tessella.Native.Zeta10.fixedSin72 +
      x.c2 * Tessella.Native.Zeta10.fixedSin36)

@[inline] def toFloatImShifted (x : Tessella.Exact.Zeta10) : Float :=
  if Tessella.Native.Zeta10.smallForFloat x then
    (floatOfInt x.c1 - floatOfInt x.c0) * sinPiOverTen +
      floatOfInt x.c2 * sinThreePiOverTen + floatOfInt x.c3
  else
    Tessella.Native.Zeta10.fixedToFloat ((x.c1 - x.c0) * Tessella.Native.Zeta10.fixedCos72 +
      x.c2 * Tessella.Native.Zeta10.fixedCos36 + x.c3 * Tessella.Native.Zeta10.conversionScale)

@[expose, inline] def intersectsBox (half : ExactHalf) (box : FloatBox) : Bool :=
  let aX := toFloatReShifted half.a
  let aY := toFloatImShifted half.a
  let bX := toFloatReShifted half.b
  let bY := toFloatImShifted half.b
  let cX := toFloatReShifted half.c
  let cY := toFloatImShifted half.c
  !(max (max aX bX) cX < box.minX ||
    box.maxX < min (min aX bX) cX ||
    max (max aY bY) cY < box.minY ||
    box.maxY < min (min aY bY) cY)

@[expose] def subdividePruned (halves : List ExactHalf) (box : FloatBox) : List ExactHalf :=
  (subdivide halves).filter (fun half => intersectsBox half box)

@[expose] def generateHalvesPrunedRotated
    (k : Nat) (radius : Int) (depth : Nat) (box : FloatBox) : List ExactHalf :=
  match depth with
  | 0 => rotatedWheel k radius
  | n + 1 => subdividePruned (generateHalvesPrunedRotated k radius n box) box

theorem generateHalvesPrunedRotated_subset (k : Nat) (radius : Int) (depth : Nat)
    (box : FloatBox) :
    ∀ x, x ∈ generateHalvesPrunedRotated k radius depth box →
      x ∈ generateHalvesRotated k radius depth := by
  induction depth with
  | zero => intro x hx; exact hx
  | succ n ih =>
      intro x hx
      simp only [generateHalvesPrunedRotated, subdividePruned, subdivide,
        List.mem_filter, List.mem_flatMap] at hx
      obtain ⟨⟨y, hy, hxy⟩, _⟩ := hx
      simp only [generateHalvesRotated, Half.iterateSubdivide, List.mem_flatMap]
      exact ⟨y, ih y hy, hxy⟩

@[expose] def tilesToFloats (tiles : Array Tile) (scale : Float := 1.0) : Array Float := Id.run do
  let mut result := #[]
  for tile in tiles do
    result := result.push (floatOfNat tile.kind.toNat)
    result := result.push (floatOfNat tile.vertices.size)
    for vertex in tile.vertices do
      result := result.push (scale * toFloatReShifted vertex)
      result := result.push (scale * toFloatImShifted vertex)
  return result

end Tessella.Native.P3
