module

public import TessellaExact.AmmannBeenker
public import TessellaExact.QuadraticInt

/-!
# Exact Ammann–Beenker acceptance window

The four coefficients are coordinates in the lattice basis
`1, ζ₈, ζ₈², ζ₈³`.  Window shifts are integer numerators with denominator
10,000.  Margins are scaled integer elements of `ℤ[√2]`; a zero margin is
resolved by the direction `(2, 0, -1, 0)` in lattice coordinates.
-/

public section

namespace TessellaExact.AmmannBeenkerWindow

abbrev Q2 := QuadraticInt 2

@[expose, inline] def nonnegSqrt2 (a b : Int) : Bool :=
  (decide (0 ≤ a) && decide (0 ≤ b)) ||
  (decide (0 ≤ a) && decide (2 * b * b ≤ a * a)) ||
  (decide (0 ≤ b) && decide (a * a ≤ 2 * b * b))

@[expose] def defaultShift : Zeta8 := ⟨1801, 2204, 3403, 2602⟩

@[expose] def sliderShift (u v : Int) : Zeta8 :=
  ⟨1801 + u, 2204, 3403 + v, 2602⟩

@[expose] def shifted (n shift : Zeta8) : Zeta8 :=
  Zeta8.add (Zeta8.scale n 10000) shift

/-- Lower and upper strip margins, paired in counterclockwise strip order. -/
@[expose] def margins (n shift : Zeta8) : List Q2 :=
  let m := shifted n shift
  [⟨-2 * m.c2 + 20000, m.c1 + m.c3⟩,
   ⟨2 * m.c2, 20000 - m.c1 - m.c3⟩,
   ⟨-2 * m.c3 + 20000, -m.c0 + m.c2 + 10000⟩,
   ⟨2 * m.c3, 10000 + m.c0 - m.c2⟩,
   ⟨2 * m.c0, -m.c1 + m.c3 + 10000⟩,
   ⟨20000 - 2 * m.c0, 10000 + m.c1 - m.c3⟩,
   ⟨2 * m.c1, -m.c0 - m.c2 + 20000⟩,
   ⟨20000 - 2 * m.c1, m.c0 + m.c2⟩]

@[expose, inline] def positiveWithTie (margin : Q2) (tiePositive : Bool) : Bool :=
  if margin.a == 0 && margin.b == 0 then tiePositive
  else nonnegSqrt2 margin.a margin.b

@[expose] def accepted (n shift : Zeta8) : Bool :=
  let m := shifted n shift
  positiveWithTie ⟨-2 * m.c2 + 20000, m.c1 + m.c3⟩ true &&
  positiveWithTie ⟨2 * m.c2, 20000 - m.c1 - m.c3⟩ false &&
  positiveWithTie ⟨-2 * m.c3 + 20000, -m.c0 + m.c2 + 10000⟩ false &&
  positiveWithTie ⟨2 * m.c3, 10000 + m.c0 - m.c2⟩ true &&
  positiveWithTie ⟨2 * m.c0, -m.c1 + m.c3 + 10000⟩ true &&
  positiveWithTie ⟨20000 - 2 * m.c0, 10000 + m.c1 - m.c3⟩ false &&
  positiveWithTie ⟨2 * m.c1, -m.c0 - m.c2 + 20000⟩ false &&
  positiveWithTie ⟨20000 - 2 * m.c1, m.c0 + m.c2⟩ true

theorem accepted_eq_margins (n shift : Zeta8) :
    accepted n shift =
      ((margins n shift).zip [true, false, false, true, true, false, false, true]).all
        (fun (margin, tiePositive) => positiveWithTie margin tiePositive) := by
  simp [accepted, margins, Bool.and_assoc]

@[expose] def step (k : Nat) : Zeta8 :=
  match k with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 1⟩

@[expose] def faceAccepted (base shift : Zeta8) (k l : Nat) : Bool :=
  accepted base shift && accepted (base + step k) shift &&
    accepted (base + step l) shift && accepted (base + step k + step l) shift

/-- The exact floor of `a / √2`; irrationality handles the negative case. -/
@[expose] def floorDivSqrt2 (a : Int) : Int :=
  let r := Nat.sqrt (a.natAbs * a.natAbs / 2)
  if a < 0 then -Int.ofNat r - 1 else Int.ofNat r

structure Query where
  minA : Int
  maxA : Int
  minB : Int
  maxB : Int

/-- Append one accepted face, refusing before exceeding the tile cap.
`neighbours` contains the four cached acceptance decisions for this base. -/
@[expose, inline] def appendFace (base shift : Zeta8) (neighbours : Array Bool)
    (k l : Nat) (ordered : k < l) (upper : l < 4)
    (maxTiles : Nat) (tiles : Array AmmannBeenker.Tile) :
    Option (Array AmmannBeenker.Tile) :=
  if neighbours[k]! && neighbours[l]! && accepted (base + step k + step l) shift then
    if maxTiles ≤ tiles.size then none
    else some (tiles.push ⟨base, k, l, ordered, upper⟩)
  else some tiles

/-- Check the six ordered pairs of four lattice directions. -/
@[expose, inline] def appendFaces (base shift : Zeta8) (neighbours : Array Bool)
    (maxTiles : Nat) (tiles : Array AmmannBeenker.Tile) :
    Option (Array AmmannBeenker.Tile) := do
  let tiles ← appendFace base shift neighbours 0 1 (by decide) (by decide) maxTiles tiles
  let tiles ← appendFace base shift neighbours 0 2 (by decide) (by decide) maxTiles tiles
  let tiles ← appendFace base shift neighbours 0 3 (by decide) (by decide) maxTiles tiles
  let tiles ← appendFace base shift neighbours 1 2 (by decide) (by decide) maxTiles tiles
  let tiles ← appendFace base shift neighbours 1 3 (by decide) (by decide) maxTiles tiles
  appendFace base shift neighbours 2 3 (by decide) (by decide) maxTiles tiles

/-- Append all accepted faces at one base, reusing its four neighbour tests. -/
@[expose, inline] def appendBase (base shift : Zeta8)
    (maxTiles : Nat) (tiles : Array AmmannBeenker.Tile) :
    Option (Array AmmannBeenker.Tile) :=
  if !accepted base shift then some tiles
  else
    let neighbours := #[accepted (base + step 0) shift,
      accepted (base + step 1) shift, accepted (base + step 2) shift,
      accepted (base + step 3) shift]
    appendFaces base shift neighbours maxTiles tiles

abbrev RangeState := Option (Option (Array AmmannBeenker.Tile)) × Array AmmannBeenker.Tile

@[expose, inline] def rangeStep
    (visit : Nat → Array AmmannBeenker.Tile → Option (Array AmmannBeenker.Tile))
    (index : Nat) (state : RangeState) : Id (ForInStep RangeState) :=
  match visit index state.2 with
  | some next => .yield (none, next)
  | none => .done (some none, #[])

@[expose, inline] def rangeResult (state : RangeState) : Option (Array AmmannBeenker.Tile) :=
  match state.1 with
  | some result => result
  | none => some state.2

/-- Visit an integer-indexed range, propagating resource-limit refusals. -/
@[expose, inline] def appendRange (count : Nat)
    (visit : Nat → Array AmmannBeenker.Tile → Option (Array AmmannBeenker.Tile))
    (initial : Array AmmannBeenker.Tile) : Option (Array AmmannBeenker.Tile) :=
  rangeResult (forIn [0:count] (none, initial) (rangeStep visit) : Id RangeState)

/-- Reconstruct one of the nine candidate bases for a parity-compatible pair. -/
@[expose, inline] def candidateBase (a b c0 c2 : Int) (i j : Nat) : Zeta8 :=
  ⟨c0 + Int.ofNat i, (a + b) / 2, c2 + Int.ofNat j - 1, (b - a) / 2⟩

/-- Visit the candidate bases for one pair of lattice coordinates. -/
@[expose, inline] def appendCandidates (a b : Int) (shift : Zeta8)
    (maxTiles : Nat) (tiles : Array AmmannBeenker.Tile) :
    Option (Array AmmannBeenker.Tile) :=
  if (a + b) % 2 != 0 then some tiles else
  let c0 := (floorDivSqrt2 (10000 * a + shift.c1 - shift.c3) - shift.c0) / 10000
  let c2 := (floorDivSqrt2 (10000 * b + shift.c1 + shift.c3) - shift.c2) / 10000
  appendRange 3 (fun i tiles =>
    appendRange 3 (fun j tiles =>
      appendBase (candidateBase a b c0 c2 i j) shift maxTiles tiles) tiles) tiles

/-- Enumerate lattice faces whose `n₁ - n₃` and `n₁ + n₃` lie in the query.
The cap conservatively counts candidate base points, including rejected points. -/
@[expose] def generateBox (query : Query) (shift : Zeta8) (maxCandidates maxTiles : Nat) :
    Option (Array AmmannBeenker.Tile) := Id.run do
  if query.maxA < query.minA || query.maxB < query.minB then return none
  let countA := Int.toNat (query.maxA - query.minA) + 1
  let countB := Int.toNat (query.maxB - query.minB) + 1
  if maxCandidates < countA * countB * 9 then return none
  return appendRange countA (fun ai tiles =>
    let a := query.minA + Int.ofNat ai
    appendRange countB (fun bi tiles =>
      let b := query.minB + Int.ofNat bi
      appendCandidates a b shift maxTiles tiles) tiles) #[]

/-- Conservative lattice query for tiles intersecting the requested viewport. -/
def viewportQuery (minX minY maxX maxY size : Float) (shift : Zeta8) : Option Query := do
  if ![minX, minY, maxX, maxY, size].all Float.isFinite ||
      size <= 0.0 || maxX < minX || maxY < minY ||
      ![shift.c0, shift.c1, shift.c2, shift.c3].all
        (fun s => decide (-2000000000 ≤ s ∧ s ≤ 2000000000)) then none else
  let r := Zeta8.invSqrtTwo
  let sx := (floatOfInt shift.c0 -
    (floatOfInt shift.c1 - floatOfInt shift.c3) * r) / 10000.0
  let sy := (floatOfInt shift.c2 -
    (floatOfInt shift.c1 + floatOfInt shift.c3) * r) / 10000.0
  let loA := (minX / size + sx) * r - 4.0
  let hiA := (maxX / size + sx) * r + 4.0
  let loB := (minY / size + sy) * r - 4.0
  let hiB := (maxY / size + sy) * r + 4.0
  if ![loA, hiA, loB, hiB].all AmmannBeenker.safeGridIndex then none else
  some ⟨loA.floor.toInt64.toInt, hiA.ceil.toInt64.toInt,
    loB.floor.toInt64.toInt, hiB.ceil.toInt64.toInt⟩

@[expose] def generate (minX minY maxX maxY size : Float) (shift : Zeta8)
    (maxCandidates maxTiles : Nat) : Option (Array AmmannBeenker.Tile) := do
  let query ← viewportQuery minX minY maxX maxY size shift
  generateBox query shift maxCandidates maxTiles

end TessellaExact.AmmannBeenkerWindow
