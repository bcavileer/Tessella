module

public import TessellaExact.QuadraticInt

/-!
# Generic periodic-lattice tiling framework over `ℤ[√d]`

Any Archimedean / uniform periodic tiling whose vertices live in a scaled
`ℤ[√d]` lattice (all 11 uniform tilings use `d = 2` or `d = 3`) is specified by
a `PeriodicSpec d`: its lattice basis `(u, v)`, base-cell tiles, and exact
regularity parameters.

Edge-to-edge matching across the entire infinite lattice `(i, j) ∈ ℤ × ℤ` is
reduced algebraically (`infinite_lattice_edge_partners`) to a small finite check
on the base cell against its 3×3 neighborhood (`di, dj ∈ {-1, 0, 1}`), avoiding
expensive kernel reduction of imperative `Array` loops.
-/

public section

namespace TessellaExact

/-- A polygon tile in a periodic `ℤ[√d]` lattice. -/
structure PeriodicTile (d : Int) where
  sides : Nat
  vertices : Array (PointQ d)
  deriving DecidableEq, Repr, Inhabited

/-- Translate every vertex of a tile by `offset`. -/
@[expose, inline] def translatePeriodicTile {d : Int} (offset : PointQ d)
    (tile : PeriodicTile d) : PeriodicTile d :=
  { tile with vertices := tile.vertices.map (fun p => p + offset) }

/-- Specification of a periodic tiling over `ℤ[√d]`. -/
structure PeriodicSpec (d : Int) where
  latticeU : PointQ d
  latticeV : PointQ d
  cellTiles : Array (PeriodicTile d)
  edgeLengthSq : QuadraticInt d
  expectedInteriorDot : Nat → Option (QuadraticInt d)

namespace PeriodicSpec

variable {d : Int}

/-- Lattice offset for cell `(i, j) ∈ ℤ × ℤ`. -/
@[expose, inline] def cellOffset (spec : PeriodicSpec d) (i j : Int) : PointQ d :=
  spec.latticeU.scale i + spec.latticeV.scale j

/-- The `t`-th tile of lattice cell `(i, j)`. -/
@[expose] def tileAt (spec : PeriodicSpec d) (i j : Int) (t : Nat) : PeriodicTile d :=
  translatePeriodicTile (spec.cellOffset i j) spec.cellTiles[t]!

theorem cellOffset_add (spec : PeriodicSpec d) (i j di dj : Int) :
    spec.cellOffset (i + di) (j + dj) =
      spec.cellOffset di dj + spec.cellOffset i j := by
  simp only [cellOffset]
  rw [← PointQ.add_scale, ← PointQ.add_scale]
  let a := spec.latticeU.scale i
  let b := spec.latticeU.scale di
  let c := spec.latticeV.scale j
  let e := spec.latticeV.scale dj
  calc
    (a + b) + (c + e) = (b + a) + (e + c) := by rw [PointQ.add_comm a b, PointQ.add_comm c e]
    _ = b + (a + (e + c)) := PointQ.add_assoc b a (e + c)
    _ = b + ((e + c) + a) := by rw [PointQ.add_comm a (e + c)]
    _ = b + (e + (c + a)) := by rw [PointQ.add_assoc e c a]
    _ = (b + e) + (c + a) := (PointQ.add_assoc b e (c + a)).symm
    _ = (b + e) + (a + c) := by rw [PointQ.add_comm c a]

/-- Check that a tile is a regular polygon matching `spec`'s edge length and
interior angle dot product. Rejects empty and unsupported polygons. -/
@[expose] def tileIsRegular (spec : PeriodicSpec d) (tile : PeriodicTile d) : Bool :=
  match spec.expectedInteriorDot tile.sides with
  | none => false
  | some expectedDot =>
    0 < tile.sides &&
    tile.vertices.size == tile.sides &&
    (List.range tile.vertices.size).all (fun i =>
      let current := tile.vertices[i]!
      let next := tile.vertices[(i + 1) % tile.vertices.size]!
      let previous := tile.vertices[(i + tile.vertices.size - 1) % tile.vertices.size]!
      (next - current).squaredLength == spec.edgeLengthSq &&
      (previous - current).dot (next - current) == expectedDot)

/-- Check that every edge `e` of every base tile `t` has a distinct reversed
edge partner `(di, dj, t', e')` in the surrounding 3×3 neighborhood. -/
@[expose] def hasDistinctNeighborPartner (spec : PeriodicSpec d)
    (t e : Nat) : Bool :=
  let base := spec.cellTiles[t]!
  let n := base.vertices.size
  let a := base.vertices[e]!
  let b := base.vertices[(e + 1) % n]!
  ([-1, 0, 1] : List Int).any (fun di =>
    ([-1, 0, 1] : List Int).any (fun dj =>
      (List.range spec.cellTiles.size).any (fun t' =>
        !(di == 0 && dj == 0 && t' == t) &&
        let other := spec.cellTiles[t']!
        let m := other.vertices.size
        let off := spec.cellOffset di dj
        (List.range m).any (fun e' =>
          other.vertices[e']! + off == b &&
          other.vertices[(e' + 1) % m]! + off == a))))

@[expose] def allBaseEdgesMatchDistinct (spec : PeriodicSpec d) : Bool :=
  (List.range spec.cellTiles.size).all (fun t =>
    (List.range spec.cellTiles[t]!.vertices.size).all (fun e =>
      spec.hasDistinctNeighborPartner t e))

private theorem translate_vertex {d : Int} (off : PointQ d) (tile : PeriodicTile d)
    (k : Nat) (hk : k < tile.vertices.size) :
    (translatePeriodicTile off tile).vertices[k]! = tile.vertices[k]! + off := by
  simp only [translatePeriodicTile]
  simp [getElem!_pos, hk]

/-- Infinite-lattice edge-to-edge matching property: every edge of every tile
in every cell `(i, j) ∈ ℤ × ℤ` has a distinct reversed-edge partner. -/
@[expose] def InfiniteEdgeMatched (spec : PeriodicSpec d) : Prop :=
  ∀ (i j : Int) (t : Nat), t < spec.cellTiles.size →
    ∀ (e : Nat), e < spec.cellTiles[t]!.vertices.size →
      ∃ (i' j' : Int) (t' e' : Nat),
        t' < spec.cellTiles.size ∧
        e' < spec.cellTiles[t']!.vertices.size ∧
        (i' ≠ i ∨ j' ≠ j ∨ t' ≠ t) ∧
        (spec.tileAt i' j' t').vertices[e']! =
          (spec.tileAt i j t).vertices[(e + 1) % spec.cellTiles[t]!.vertices.size]! ∧
        (spec.tileAt i' j' t').vertices[(e' + 1) % spec.cellTiles[t']!.vertices.size]! =
          (spec.tileAt i j t).vertices[e]!

/-- Algebraic infinite-lattice edge-to-edge theorem: if the finite 3×3
base-cell check `allBaseEdgesMatchDistinct` passes, then `InfiniteEdgeMatched`
holds across the entire plane `ℤ × ℤ`. -/
theorem infinite_lattice_edge_partners (spec : PeriodicSpec d)
    (hmatch : spec.allBaseEdgesMatchDistinct = true) :
    spec.InfiniteEdgeMatched := by
  intro i j t ht e he
  simp only [allBaseEdgesMatchDistinct, List.all_eq_true, List.mem_range] at hmatch
  have hte := hmatch t ht e he
  simp only [hasDistinctNeighborPartner, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_iff_eq, beq_eq_false_iff_ne] at hte
  obtain ⟨di, _, dj, _, t', ht', hne, e', he', hb, ha⟩ := hte
  refine ⟨i + di, j + dj, t', e', ht', he', ?_, ?_, ?_⟩
  · rcases hne with (hdi | hdj) | htne
    · left; omega
    · right; left; omega
    · right; right; exact htne
  · have hm : 0 < spec.cellTiles[t]!.vertices.size := Nat.zero_lt_of_lt he
    have he1 : (e + 1) % spec.cellTiles[t]!.vertices.size <
        spec.cellTiles[t]!.vertices.size := Nat.mod_lt _ hm
    simp only [tileAt]
    rw [translate_vertex _ _ e' he', translate_vertex _ _ _ he1,
      cellOffset_add, ← PointQ.add_assoc, hb]
  · have hm : 0 < spec.cellTiles[t']!.vertices.size := Nat.zero_lt_of_lt he'
    have he1 : (e' + 1) % spec.cellTiles[t']!.vertices.size <
        spec.cellTiles[t']!.vertices.size := Nat.mod_lt _ hm
    simp only [tileAt]
    rw [translate_vertex _ _ _ he1, translate_vertex _ _ e he,
      cellOffset_add, ← PointQ.add_assoc, ha]

/-- The side counts of exact tile corners coinciding with `target` in the
surrounding 3×3 lattice-cell window. -/
@[expose] def vertexSidesInWindow (spec : PeriodicSpec d)
    (target : PointQ d) : List Nat :=
  let tiles := spec.cellTiles.toList
  ([-1, 0, 1] : List Int).flatMap fun di =>
    ([-1, 0, 1] : List Int).flatMap fun dj =>
      (List.range tiles.length).flatMap fun t =>
        (List.range tiles[t]!.vertices.size).filterMap fun e =>
          if tiles[t]!.vertices.toList[e]! + spec.cellOffset di dj == target then
            some tiles[t]!.sides
          else
            none

/-- Count how many corners of tiles with `sides` sides coincide with `target`
in the surrounding 3×3 lattice-cell window. -/
@[expose] def vertexSideCountInWindow (spec : PeriodicSpec d)
    (target : PointQ d) (sides : Nat) : Nat :=
  (spec.vertexSidesInWindow target).filter (· == sides) |>.length

/-- An inclusive rectangle of lattice-cell indices. -/
structure CellWindow where
  minI : Int
  maxI : Int
  minJ : Int
  maxJ : Int
  deriving Repr, DecidableEq

/-- Number of cells in a window, or zero when either interval is inverted. -/
def CellWindow.count (window : CellWindow) : Nat :=
  if window.maxI < window.minI || window.maxJ < window.minJ then 0
  else (Int.toNat (window.maxI - window.minI) + 1) *
    (Int.toNat (window.maxJ - window.minJ) + 1)

/-- Limit checked before converting a lattice coordinate from `Float` to
`Int64`; it leaves room for floor, ceiling, and the extra cell of padding. -/
def maxWindowIndex : Float := floatOfNat 1000000000000

def safeWindowIndex (value : Float) : Bool :=
  value.isFinite && -maxWindowIndex <= value && value <= maxWindowIndex

theorem safeWindowIndex_sound (value : Float) (h : safeWindowIndex value = true) :
    value.isFinite = true ∧ -maxWindowIndex ≤ value ∧ value ≤ maxWindowIndex := by
  simp only [safeWindowIndex, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

def windowCorners (ux uy vx vy minX minY maxX maxY reach : Float) :
    Array (Float × Float) :=
  let det := ux * vy - uy * vx
  let latticeAt := fun (x y : Float) =>
    ((x * vy - y * vx) / det, (y * ux - x * uy) / det)
  #[latticeAt (minX - reach) (minY - reach),
    latticeAt (maxX + reach) (minY - reach),
    latticeAt (maxX + reach) (maxY + reach),
    latticeAt (minX - reach) (maxY + reach)]

def limitWindow (maxCells : Nat) (window : CellWindow) : Option CellWindow :=
  if window.maxI < window.minI || window.maxJ < window.minJ then none
  else if maxCells < window.count then none else some window

theorem limitWindow_count_le (maxCells : Nat) (window result : CellWindow)
    (h : limitWindow maxCells window = some result) : result.count ≤ maxCells := by
  unfold limitWindow at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i hcount
      cases h
      omega

/-- A guarded inclusive window for a Float-valued lattice basis. `reach` must
bound the absolute x and y displacement of every tile vertex from its cell
origin. The caller must enforce that geometric condition for its own tiles.
Non-finite inputs, a singular basis, unsafe indices, and oversized windows are
rejected before generating any cells. -/
def boundsWindowFloat
    (ux uy vx vy minX minY maxX maxY reach : Float) (maxCells : Nat) :
    Option CellWindow := do
  if ![ux, uy, vx, vy, minX, minY, maxX, maxY, reach].all Float.isFinite ||
      maxX < minX || maxY < minY || reach < 0.0 then
    none
  else
    let det := ux * vy - uy * vx
    if !det.isFinite || det == 0.0 then
      none
    else
      let corners := windowCorners ux uy vx vy minX minY maxX maxY reach
      if !corners.all (fun p => safeWindowIndex p.1 && safeWindowIndex p.2) then
        none
      else
        let limits := corners.foldl (fun (limits : CellWindow) (point : Float × Float) =>
          { minI := min limits.minI point.1.floor.toInt64.toInt
            maxI := max limits.maxI point.1.ceil.toInt64.toInt
            minJ := min limits.minJ point.2.floor.toInt64.toInt
            maxJ := max limits.maxJ point.2.ceil.toInt64.toInt })
          ⟨Int64.maxValue.toInt, Int64.minValue.toInt,
           Int64.maxValue.toInt, Int64.minValue.toInt⟩
        let window : CellWindow :=
          ⟨limits.minI - 1, limits.maxI + 1, limits.minJ - 1, limits.maxJ + 1⟩
        limitWindow maxCells window

/-- A returned window never exceeds the caller's cell-count limit. -/
theorem boundsWindowFloat_count_le
    (ux uy vx vy minX minY maxX maxY reach : Float) (maxCells : Nat)
    (window : CellWindow)
    (h : boundsWindowFloat ux uy vx vy minX minY maxX maxY reach maxCells = some window) :
    window.count ≤ maxCells := by
  unfold boundsWindowFloat at h
  split at h
  · contradiction
  · try dsimp only at h
    split at h
    · contradiction
    · try dsimp only at h
      split at h
      · contradiction
      · exact limitWindow_count_le _ _ _ h

/-- A returned window has checked every coordinate before conversion. -/
theorem boundsWindowFloat_corners_safe
    (ux uy vx vy minX minY maxX maxY reach : Float) (maxCells : Nat)
    (window : CellWindow)
    (h : boundsWindowFloat ux uy vx vy minX minY maxX maxY reach maxCells = some window) :
    (windowCorners ux uy vx vy minX minY maxX maxY reach).all
      (fun p => safeWindowIndex p.1 && safeWindowIndex p.2) = true := by
  unfold boundsWindowFloat at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · contradiction
    · try dsimp only at h
      split at h
      · contradiction
      · rename_i hsafe
        cases hc : (windowCorners ux uy vx vy minX minY maxX maxY reach).all
            (fun p => safeWindowIndex p.1 && safeWindowIndex p.2) with
        | false => simp [hc] at hsafe
        | true => rfl

/-- Generate exact tiles for lattice indices in `[minI, maxI] × [minJ, maxJ]`. -/
@[expose] def generateCells (spec : PeriodicSpec d)
    (minI maxI minJ maxJ : Int) : Array (PeriodicTile d) := Id.run do
  let mut tiles := #[]
  if maxI < minI || maxJ < minJ then return tiles
  let countI := Int.toNat (maxI - minI) + 1
  let countJ := Int.toNat (maxJ - minJ) + 1
  for diJ in [0:countJ] do
    let j := minJ + Int.ofNat diJ
    for diI in [0:countI] do
      let i := minI + Int.ofNat diI
      let offset := spec.cellOffset i j
      for tile in spec.cellTiles do
        tiles := tiles.push (translatePeriodicTile offset tile)
  return tiles

end PeriodicSpec

end TessellaExact
