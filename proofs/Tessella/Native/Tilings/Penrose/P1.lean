module

public import Tessella.Exact.Tilings.Penrose.P1Generator
public import Tessella.Native.FloatUtil
public import Tessella.Native.Algebra.Zeta10


/-!
# Tessella.Native.Tilings.Penrose.P1

* **Assurance tier:** Runtime / native boundary (Mathlib-free, allows {name}`Float`).
* **Proof boundary:** Host-facing {name}`Float` conversion, viewport guards, or C export; exact mathematical properties are proved in {lit}`Tessella.Proofs`.
-/

public section

namespace Tessella.Native.P1

open Tessella.Exact Tessella.Exact.P1 Tessella.Native

structure Box where
  minX : Float
  minY : Float
  maxX : Float
  maxY : Float

@[noinline] def centerRoundoffFactor : Float := 1.0e-12

@[expose] def centerInside (point : Tessella.Exact.Zeta10) (box : Box) (reach : Float) : Bool :=
  let x := Tessella.Native.Zeta10.fastToFloatRe point
  let y := Tessella.Native.Zeta10.fastToFloatIm point
  -- Points well inside the box need no expensive cancellation-safe conversion.
  let margin := centerRoundoffFactor * (1.0 + reach.abs + (floatOfInt point.c0).abs +
    (floatOfInt point.c1).abs + (floatOfInt point.c2).abs + (floatOfInt point.c3).abs)
  let minX := box.minX - reach
  let maxX := box.maxX + reach
  let minY := box.minY - reach
  let maxY := box.maxY + reach
  if x > minX + margin && x < maxX - margin &&
      y > minY + margin && y < maxY - margin then true else
  let preciseX := Tessella.Native.Zeta10.toFloatRe point
  let preciseY := Tessella.Native.Zeta10.toFloatIm point
  preciseX > minX && preciseX < maxX && preciseY > minY && preciseY < maxY

@[expose] def expandChild (box : Box) (reach : Float) (maxChildren : Nat)
    (next : PatchTile) (s : FilterState) : Id (ForInStep FilterState) :=
  let expanded := s.2
  if !safePoint next.center then .done (some none, expanded) else
  if centerInside next.center box reach then
    if maxChildren ≤ expanded.size then .done (some none, expanded)
    else .yield (none, expanded.push next)
  else .yield (none, expanded)

@[expose] def expandParent (scale : Tessella.Exact.Zeta10) (box : Box) (reach : Float)
    (maxChildren : Nat) (tile : PatchTile) (s : FilterState) : Id (ForInStep FilterState) :=
  let final := forIn (children tile scale) (none, s.2) (expandChild box reach maxChildren)
  match final.1 with
  | some result => .done (some result, final.2)
  | none => .yield (none, final.2)

@[expose] def expandTiles (tiles : Array PatchTile) (scale : Tessella.Exact.Zeta10)
    (box : Box) (reach : Float) (maxChildren : Nat) : Option (Array PatchTile) :=
  let final := forIn tiles (none, #[]) (expandParent scale box reach maxChildren)
  match final.1 with
  | some result => result
  | none => some final.2

@[expose] def generateStep (depth : Nat) (box : Box) (maxTiles maxChildren : Nat)
    (step : Nat) (s : FilterState) : Id (ForInStep FilterState) :=
  let scale := Tessella.Exact.Zeta10.pow inflation (depth - step - 1)
  let inverseScale := Tessella.Exact.Zeta10.pow deflation (depth - step - 1)
  if !safePoint scale then .done (some none, s.2) else
  let levelScale := Tessella.Native.Zeta10.toFloatRe scale
  let reach := 8.0 * (2.0 * Tessella.Native.Zeta10.sinPiOverFive) * levelScale
  if !reach.isFinite || reach <= 0.0 then .done (some none, s.2) else
  match expandTiles s.2 scale box reach maxChildren with
  | none => .done (some none, s.2)
  | some expanded =>
    match dedupAndFilter expanded scale inverseScale with
    | none => .done (some none, s.2)
    | some deduped =>
      if maxTiles < deduped.size then .done (some none, s.2)
      else .yield (none, deduped)

/-- Exact substitution with Float viewport pruning and explicit resource limits. -/
@[expose] def generate (depth : Nat) (box : Box) (maxTiles maxChildren : Nat) :
    Option (Array PatchTile) :=
  if depth == 0 || depth > 24 ||
      ![box.minX, box.minY, box.maxX, box.maxY].all Float.isFinite ||
      box.maxX < box.minX || box.maxY < box.minY then none else
  let initial : FilterState := (none, #[⟨.star, Tessella.Exact.Zeta10.zero, 0, false⟩])
  let final := forIn [0:depth] initial (generateStep depth box maxTiles maxChildren)
  match final.1 with
  | some result => result
  | none => some final.2

/-- Emit world coordinates; the exact generator frame is rotated by 90°. -/
@[expose] def render (radius : Float) (tiles : Array PatchTile) : Option FloatArray := Id.run do
  if !outputPointsSafe tiles then return none
  let mut result := FloatArray.emptyWithCapacity 0
  for tile in tiles do
    let vertices := outline tile Tessella.Exact.Zeta10.one
    result := result.push (floatOfNat tile.kind.toNat)
    result := result.push (floatOfNat vertices.size)
    for point in vertices do
      let x := -Tessella.Native.Zeta10.toFloatIm point * radius / 2.0
      let y := Tessella.Native.Zeta10.toFloatRe point * radius / 2.0
      if !x.isFinite || !y.isFinite then return none
      result := result.push x
      result := result.push y
  return some result

end Tessella.Native.P1
