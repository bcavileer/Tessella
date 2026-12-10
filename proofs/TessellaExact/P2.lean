module

public import TessellaExact.Zeta10

/-!
# Exact P2 generator

This is the thinnest executable Penrose slice. It starts from a unit-style
fivefold wheel in `ℤ[ζ₁₀]`, subdivides with the exact inverse golden ratio and
merges exact seam pairs. Rotation and host Float output remain boundary
concerns.
-/

public section

namespace TessellaExact.P2

/-- An exact P2 half triangle. -/
structure Half where
  /-- `false` is a kite half and `true` is a dart half. -/
  kind : Bool
  a : Zeta10
  b : Zeta10
  c : Zeta10
  deriving DecidableEq, Repr, Inhabited

/-- A whole tile emitted by exact seam pairing. -/
structure Tile where
  /-- Stable kite/dart color index. -/
  kind : Bool
  vertices : Array Zeta10
  deriving DecidableEq, Repr

/-- The exact inverse golden ratio in `ℤ[ζ₁₀]`. -/
@[expose] def inverseGoldenRatio : Zeta10 :=
  Zeta10.zeta + Zeta10.pow Zeta10.zeta 9 - Zeta10.one

/-- Interpolate on an exact cyclotomic segment. -/
@[expose, inline] def lineMap (a b : Zeta10) : Zeta10 :=
  (Zeta10.one - inverseGoldenRatio) * a + inverseGoldenRatio * b

/-- The two exact P2 substitution branches. -/
@[expose] def children (tri : Half) : List Half :=
  if tri.kind = false then
    let q := lineMap tri.a tri.b
    let r := lineMap tri.b tri.c
    [⟨true, r, q, tri.b⟩, ⟨false, q, tri.a, r⟩, ⟨false, tri.c, tri.a, r⟩]
  else
    let p := lineMap tri.c tri.a
    [⟨true, tri.b, p, tri.a⟩, ⟨false, p, tri.c, tri.b⟩]

/- An exact seed at one of the five wheel axes. -/
@[expose] def wheelHalf (radius : Int) (i : Nat) (positive : Bool) : Half :=
  let axis := Zeta10.scale (Zeta10.pow Zeta10.zeta (2 * i)) radius
  if positive then
    ⟨false, axis, Zeta10.zero, axis * Zeta10.zeta⟩
  else
    ⟨false, axis, Zeta10.zero, axis * Zeta10.pow Zeta10.zeta 9⟩

/-- An integer-scaled, unrotated P2 wheel. -/
@[expose] def initialWheel (radius : Int) : List Half :=
  [wheelHalf radius 0 true, wheelHalf radius 0 false,
    wheelHalf radius 1 true, wheelHalf radius 1 false,
    wheelHalf radius 2 true, wheelHalf radius 2 false,
    wheelHalf radius 3 true, wheelHalf radius 3 false,
    wheelHalf radius 4 true, wheelHalf radius 4 false]

/-- One exact finite subdivision level. -/
@[expose] def subdivide (halves : List Half) : List Half :=
  halves.flatMap children

/-- Subdivide a finite P2 patch by an exact natural depth. -/
@[expose] def generateHalves (radius : Int) (depth : Nat) : List Half :=
  match depth with
  | 0 => initialWheel radius
  | n + 1 => subdivide (generateHalves radius n)

/-- Exact unordered seam equality, including endpoint reversal. -/
@[expose] def sameSeam (left right : Half) : Bool :=
  left.kind == right.kind &&
    ((left.b == right.b && left.c == right.c) ||
      (left.b == right.c && left.c == right.b))

/-- Find the unique partner of one exact half. -/
@[expose] def partnerIndex (halves : List Half) (index : Nat) : Option Nat :=
  let matchedIndices := List.range halves.length |>.filter (fun i =>
    i != index && sameSeam halves[index]! halves[i]!)
  match matchedIndices with
  | [i] => some i
  | _ => none

/-- Merge exact pairs and preserve unmatched boundary halves as triangles. -/
@[expose] def mergeHalves (halves : List Half) : Array Tile := Id.run do
  let mut used : Array Bool := Array.replicate halves.length false
  let mut tiles := #[]
  for i in [0:halves.length] do
    if !used[i]! then
      match partnerIndex halves i with
      | some j =>
          let first := halves[i]!
          let second := halves[j]!
          tiles := tiles.push
            ⟨first.kind, #[first.a, first.b, second.a, first.c]⟩
          used := used.set! i true
          used := used.set! j true
      | none =>
          let half := halves[i]!
          tiles := tiles.push ⟨half.kind, #[half.a, half.b, half.c]⟩
  return tiles

/-- Exact whole-tile P2 output for a finite unit-oriented patch. -/
@[expose] def generateTiles (radius : Int) (depth : Nat) : Array Tile :=
  mergeHalves (generateHalves radius depth)

/-- Flatten exact P2 tiles into `[kind, sides, re, im, ...]` Float records. -/
@[expose] def tilesToFloats (tiles : Array Tile) : Array Float := Id.run do
  let mut result := #[]
  for tile in tiles do
    result := result.push (Float.ofNat tile.vertices.size)
    result := result.push (Float.ofNat tile.vertices.size)
    for vertex in tile.vertices do
      result := result.push vertex.toFloatRe
      result := result.push vertex.toFloatIm
  return result

/-- The bounded exact P2 host payload for the first prototype. -/
@[expose] def generateFloats (radius : Int) (depth : Nat) : Array Float :=
  tilesToFloats (generateTiles radius depth)

end TessellaExact.P2
