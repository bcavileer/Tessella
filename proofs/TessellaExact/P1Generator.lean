module

public import TessellaExact.P1
public import Std.Data.HashMap

/-!
# Exact P1 substitution

Coordinates are twice the unit-pentagon circumradius, in a frame rotated 90°
from the host. This keeps diamond centers and vertices in `ℤ[ζ₁₀]`.
-/

public section

namespace TessellaExact.P1

inductive Kind where
  | pent | star | boat | diamond
  deriving BEq, DecidableEq, Hashable, Inhabited, Repr

theorem star_beq_star : (Kind.star == Kind.star) = true := by decide
theorem boat_beq_star : (Kind.boat == Kind.star) = false := by decide

def Kind.toNat : Kind → Nat
  | .pent => 0
  | .star => 1
  | .boat => 2
  | .diamond => 3

structure PatchTile where
  kind : Kind
  center : Zeta10
  rotation : Nat
  candidate : Bool
  deriving Repr

@[expose] def inflation : Zeta10 := goldenRatio * goldenRatio

@[expose] def deflation : Zeta10 := Zeta10.one - inverseGoldenRatio

theorem inflation_mul_deflation : inflation * deflation = Zeta10.one := rfl

@[expose] def twicePhi : Zeta10 := Zeta10.scale goldenRatio 2
@[expose] def twiceInflation : Zeta10 := Zeta10.scale inflation 2
@[expose] def diamondCenter : Zeta10 := Zeta10.one + twicePhi
@[expose] def diamondTip : Zeta10 := twicePhi - Zeta10.one
@[expose] def diamondSide : Zeta10 :=
  (Zeta10.zeta - Zeta10.pow Zeta10.zeta 9) * inverseGoldenRatio
@[expose] def anchor : Zeta10 := inflation * diamondTip - twicePhi

@[expose] def baseOutline (kind : Kind) : Array Zeta10 :=
  match kind with
  | .pent => pentOutline.map (fun v => Zeta10.scale v 2)
  | .star => starOutline.map (fun v => Zeta10.scale v 2)
  | .boat => boatOutline.map (fun v => Zeta10.scale v 2)
  | .diamond => #[diamondTip, diamondSide, -diamondTip, -diamondSide]

@[expose] def outline (tile : PatchTile) (scale : Zeta10) : Array Zeta10 :=
  (baseOutline tile.kind).map (fun v => tile.center + Zeta10.rotate tile.rotation (scale * v))

/-- Every doubled prototile edge is a tenth-root rotation of the doubled
common edge. -/
@[expose] def BaseEdges (kind : Kind) : Prop :=
  ∀ i : Fin (baseOutline kind).size, ∃ k : Fin 10,
    (baseOutline kind)[(i.val + 1) % (baseOutline kind).size]! -
      (baseOutline kind)[i.val]! =
      Zeta10.rotate k.val (Zeta10.scale diamondEdge 2)

@[expose] def child (parent : PatchTile) (scale : Zeta10) (kind : Kind)
    (offset : Zeta10) (rotation : Nat) (candidate : Bool := false) : PatchTile :=
  ⟨kind, parent.center + Zeta10.rotate parent.rotation (scale * offset),
    (parent.rotation + rotation) % 10, candidate⟩

@[expose] def children (parent : PatchTile) (scale : Zeta10) : Array PatchTile := Id.run do
  let mut result := #[]
  match parent.kind with
  | .pent =>
    result := result.push (child parent scale .pent Zeta10.zero 1)
    for k in [0:5] do
      result := result.push (child parent scale .pent (Zeta10.rotate (2 * k) twicePhi) (2 * k))
      result := result.push (child parent scale .diamond
        (Zeta10.rotate (2 * k + 1) diamondCenter) (2 * k + 1) true)
  | .star | .boat =>
    result := result.push (child parent scale .star Zeta10.zero 1)
    let ks := if parent.kind == .star then #[0, 1, 2, 3, 4] else #[4, 0, 1]
    for k in ks do
      result := result.push (child parent scale .pent (Zeta10.rotate (2 * k) twicePhi) (2 * k + 5))
      result := result.push (child parent scale .boat (Zeta10.rotate (2 * k) twiceInflation) (2 * k))
  | .diamond =>
    result := result.push (child parent scale .pent (anchor - twicePhi) 0)
    result := result.push (child parent scale .star anchor 0)
    result := result.push (child parent scale .boat (-anchor) 5)
  return result

def key (tile : PatchTile) : Zeta10 × Kind × Nat :=
  (tile.center, tile.kind,
    tile.rotation % (match tile.kind with | .pent | .star => 2 | .boat => 10 | .diamond => 5))

/-- Exact sign of `a + bφ`. -/
def signPhi (a b : Int) : Int :=
  let x := 2 * a + b
  if b == 0 then compareInt x 0
  else if x ≥ 0 && b > 0 then 1
  else if x ≤ 0 && b < 0 then -1
  else if x < 0 then compareInt (5 * b * b) (x * x)
  else compareInt (x * x) (5 * b * b)
where
  compareInt (x y : Int) : Int := if x < y then -1 else if x > y then 1 else 0

def ySign (p : Zeta10) : Int := signPhi p.c1 (p.c2 + p.c3)

def crossSign (a b : Zeta10) : Int :=
  let d01 := a.c0 * b.c1 - a.c1 * b.c0
  let d12 := a.c1 * b.c2 - a.c2 * b.c1
  let d23 := a.c2 * b.c3 - a.c3 * b.c2
  let d02 := a.c0 * b.c2 - a.c2 * b.c0
  let d13 := a.c1 * b.c3 - a.c3 * b.c1
  let d03 := a.c0 * b.c3 - a.c3 * b.c0
  signPhi (d01 + d12 + d23) (d02 + d13 + d03)

/-- Ray crossing with exact cyclotomic comparisons. -/
def containsPoint (vertices : Array Zeta10) (point : Zeta10) : Bool := Id.run do
  let mut inside := false
  for i in [0:vertices.size] do
    let a := vertices[i]! - point
    let b := vertices[(i + 1) % vertices.size]! - point
    let ya := ySign a
    let yb := ySign b
    if (ya > 0) != (yb > 0) then
      let cross := crossSign a b
      if (cross > 0 && yb > ya) || (cross < 0 && yb < ya) then
        inside := !inside
  return inside

@[expose] def safeCoefficient (n : Int) : Bool :=
  -1000000000000 ≤ n && n ≤ 1000000000000

@[expose] def safePoint (p : Zeta10) : Bool :=
  safeCoefficient p.c0 && safeCoefficient p.c1 &&
    safeCoefficient p.c2 && safeCoefficient p.c3

structure Box where
  minX : Float
  minY : Float
  maxX : Float
  maxY : Float

private def cellCoordinate (a b : Int) : Option Int := Id.run do
  let approx := (floatOfInt a + floatOfInt b * ((1.0 + Float.sqrt 5.0) / 2.0)) / 32.0
  if !approx.isFinite || approx.abs > 100000000.0 then return none
  let guess := approx.floor.toInt64.toInt
  for q in [guess, guess - 1, guess + 1] do
    if signPhi (a - 32 * q) b ≥ 0 && signPhi (a - 32 * (q + 1)) b < 0 then
      return some q
  return none

/-- Cell coordinates use the exact basis `1, ζ`; Float only guesses the
integer, which is checked against exact `ℤ[φ]` comparisons. -/
def cell (point inverseScale : Zeta10) : Option (Int × Int) := do
  let normalized := point * inverseScale
  if !safePoint normalized then none else
  let x ← cellCoordinate (normalized.c0 - normalized.c2) (-normalized.c3)
  let y ← cellCoordinate normalized.c1 (normalized.c2 + normalized.c3)
  some (x, y)

abbrev DedupState :=
  Option (Option (Array PatchTile)) × Std.HashMap (Zeta10 × Kind × Nat) Nat × Array PatchTile

@[expose] def dedupStep (tile : PatchTile) (s : DedupState) : Id (ForInStep DedupState) :=
  let seen := s.2.1
  let unique := s.2.2
  match seen[key tile]? with
  | some index =>
    match unique[index]? with
    | some previous =>
      let updated := {previous with candidate := previous.candidate && tile.candidate}
      .yield (none, seen, unique.set! index updated)
    | none => .done (some none, seen, unique)
  | none => .yield (none, seen.insert (key tile) unique.size, unique.push tile)

@[expose] def deduplicateTiles (tiles : Array PatchTile) : Option (Array PatchTile) :=
  let final := forIn tiles (none, {}, #[]) dedupStep
  match final.1 with
  | some result => result
  | none => some final.2.2

def buildBuckets (unique : Array PatchTile) (scale inverseScale : Zeta10) :
    Option (Std.HashMap (Int × Int) (Array (Array Zeta10))) := Id.run do
  let mut buckets : Std.HashMap (Int × Int) (Array (Array Zeta10)) := {}
  for tile in unique do
    if !(tile.kind == .diamond && tile.candidate) then
      let some bucket := cell tile.center inverseScale | return none
      let vertices := outline tile scale
      if !vertices.all safePoint then return none
      buckets := buckets.insert bucket ((buckets[bucket]?.getD #[]).push vertices)
  return some buckets

def hasCollision (tile : PatchTile) (x y : Int)
    (buckets : Std.HashMap (Int × Int) (Array (Array Zeta10))) : Bool := Id.run do
  let mut collision := false
  for dx in [-1, 0, 1] do
    for dy in [-1, 0, 1] do
      for vertices in buckets[(x + dx, y + dy)]?.getD #[] do
        if containsPoint vertices tile.center then
          collision := true
          break
  return collision

abbrev FilterState := Option (Option (Array PatchTile)) × Array PatchTile

@[expose] def filterStep (buckets : Std.HashMap (Int × Int) (Array (Array Zeta10)))
    (inverseScale : Zeta10) (tile : PatchTile) (s : FilterState) :
    Id (ForInStep FilterState) :=
  let result := s.2
  if tile.kind == .diamond && tile.candidate then
    match cell tile.center inverseScale with
    | none => .done (some none, result)
    | some (x, y) =>
      if !hasCollision tile x y buckets then .yield (none, result.push tile)
      else .yield (none, result)
  else .yield (none, result.push tile)

@[expose] def filterCandidates (unique : Array PatchTile)
    (buckets : Std.HashMap (Int × Int) (Array (Array Zeta10)))
    (inverseScale : Zeta10) : Option (Array PatchTile) :=
  let final := forIn unique (none, #[]) (filterStep buckets inverseScale)
  match final.1 with
  | some result => result
  | none => some final.2

/-- Deduplicate by exact centers and rotations, and remove notch candidates
whose centers lie in another tile. The bucket index only narrows the exact
point-in-polygon tests. -/
@[expose] def dedupAndFilter (tiles : Array PatchTile) (scale inverseScale : Zeta10) :
    Option (Array PatchTile) := do
  if !safePoint scale then none else
  let unique ← deduplicateTiles tiles
  let buckets ← buildBuckets unique scale inverseScale
  filterCandidates unique buckets inverseScale

@[noinline] def centerRoundoffFactor : Float := 1.0e-12

@[expose] def centerInside (point : Zeta10) (box : Box) (reach : Float) : Bool :=
  let x := point.fastToFloatRe
  let y := point.fastToFloatIm
  -- Points well inside the box need no expensive cancellation-safe conversion.
  let margin := centerRoundoffFactor * (1.0 + reach.abs + (floatOfInt point.c0).abs +
    (floatOfInt point.c1).abs + (floatOfInt point.c2).abs + (floatOfInt point.c3).abs)
  let minX := box.minX - reach
  let maxX := box.maxX + reach
  let minY := box.minY - reach
  let maxY := box.maxY + reach
  if x > minX + margin && x < maxX - margin &&
      y > minY + margin && y < maxY - margin then true else
  let preciseX := point.toFloatRe
  let preciseY := point.toFloatIm
  preciseX > minX && preciseX < maxX && preciseY > minY && preciseY < maxY

@[expose] def expandChild (box : Box) (reach : Float) (maxChildren : Nat)
    (next : PatchTile) (s : FilterState) : Id (ForInStep FilterState) :=
  let expanded := s.2
  if !safePoint next.center then .done (some none, expanded) else
  if centerInside next.center box reach then
    if maxChildren ≤ expanded.size then .done (some none, expanded)
    else .yield (none, expanded.push next)
  else .yield (none, expanded)

@[expose] def expandParent (scale : Zeta10) (box : Box) (reach : Float)
    (maxChildren : Nat) (tile : PatchTile) (s : FilterState) : Id (ForInStep FilterState) :=
  let final := forIn (children tile scale) (none, s.2) (expandChild box reach maxChildren)
  match final.1 with
  | some result => .done (some result, final.2)
  | none => .yield (none, final.2)

@[expose] def expandTiles (tiles : Array PatchTile) (scale : Zeta10)
    (box : Box) (reach : Float) (maxChildren : Nat) : Option (Array PatchTile) :=
  let final := forIn tiles (none, #[]) (expandParent scale box reach maxChildren)
  match final.1 with
  | some result => result
  | none => some final.2

@[expose] def generateStep (depth : Nat) (box : Box) (maxTiles maxChildren : Nat)
    (step : Nat) (s : FilterState) : Id (ForInStep FilterState) :=
  let scale := Zeta10.pow inflation (depth - step - 1)
  let inverseScale := Zeta10.pow deflation (depth - step - 1)
  if !safePoint scale then .done (some none, s.2) else
  let levelScale := scale.toFloatRe
  let reach := 8.0 * (2.0 * Zeta10.sinPiOverFive) * levelScale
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
  let initial : FilterState := (none, #[⟨.star, Zeta10.zero, 0, false⟩])
  let final := forIn [0:depth] initial (generateStep depth box maxTiles maxChildren)
  match final.1 with
  | some result => result
  | none => some final.2

@[expose] def outputPointsSafe (tiles : Array PatchTile) : Bool :=
  tiles.toList.all fun tile => (outline tile Zeta10.one).toList.all safePoint

/-- Emit world coordinates; the exact generator frame is rotated by 90°. -/
@[expose] def render (radius : Float) (tiles : Array PatchTile) : Option FloatArray := Id.run do
  if !outputPointsSafe tiles then return none
  let mut result := FloatArray.emptyWithCapacity 0
  for tile in tiles do
    let vertices := outline tile Zeta10.one
    result := result.push (floatOfNat tile.kind.toNat)
    result := result.push (floatOfNat vertices.size)
    for point in vertices do
      let x := -point.toFloatIm * radius / 2.0
      let y := point.toFloatRe * radius / 2.0
      if !x.isFinite || !y.isFinite then return none
      result := result.push x
      result := result.push y
  return some result

end TessellaExact.P1
