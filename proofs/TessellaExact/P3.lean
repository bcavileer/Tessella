module

public import TessellaExact.P2
import Std.Tactic.BVDecide

/-!
# Exact Penrose P3 generator over `ℤ[ζ₁₀]`

Uses the same `ℤ[ζ₁₀]` ring and `P2.lineMap` (`1 / φ`) as `TessellaExact.P2`,
with carrier-polymorphic `Half P`, `Kind` (`acute | gnomon`), universal
naturality `Half.children_map` / `Half.iterateSubdivide_map`, and a proved
bucketed seam merge (`mergeHalves_fast_eq_spec`).

At the Float boundary, multiplying by `exp(-iπ/10)` aligns the exact `ζ₁₀ ^ i`
rays with `penrose.ts`'s `initialWheel(radius, 'P3', rotation)` using only two
multiplications per coordinate.
-/

public section

namespace TessellaExact.P3

/-- Whether a P3 half-triangle is an acute (thin-rhombus) or gnomon (thick-rhombus) half. -/
inductive Kind where
  | acute
  | gnomon
  deriving DecidableEq, Repr, Inhabited

namespace Kind

@[expose, inline] def toBool : Kind → Bool
  | .acute => false
  | .gnomon => true

@[expose, inline] def ofBool : Bool → Kind
  | false => .acute
  | true => .gnomon

@[expose, inline] def toNat : Kind → Nat
  | .acute => 0
  | .gnomon => 1

@[simp] theorem toBool_ofBool (b : Bool) : (ofBool b).toBool = b := by
  cases b <;> rfl

@[simp] theorem ofBool_toBool (k : Kind) : ofBool k.toBool = k := by
  cases k <;> rfl

end Kind

/-- A P3 half-triangle over any point carrier `P`. -/
structure Half (P : Type) where
  kind : Kind
  a : P
  b : P
  c : P
  deriving DecidableEq, Repr, Inhabited

namespace Half

@[expose, inline] def map (f : P → Q) (h : Half P) : Half Q :=
  ⟨h.kind, f h.a, f h.b, f h.c⟩

/-- The two P3 Robinson subdivision branches over any interpolation `lm`. -/
@[expose, inline] def children (lm : P → P → P) (tri : Half P) : List (Half P) :=
  match tri.kind with
  | .acute =>
      let p := lm tri.a tri.b
      [⟨.acute, tri.c, p, tri.b⟩, ⟨.gnomon, p, tri.c, tri.a⟩]
  | .gnomon =>
      let q := lm tri.b tri.a
      let r := lm tri.b tri.c
      [⟨.gnomon, r, tri.c, tri.a⟩, ⟨.gnomon, q, r, tri.b⟩, ⟨.acute, r, q, tri.a⟩]

@[expose] def iterateSubdivide (lm : P → P → P) (roots : List (Half P)) :
    Nat → List (Half P)
  | 0 => roots
  | n + 1 => (iterateSubdivide lm roots n).flatMap (children lm)

@[simp] theorem children_map (f : P → Q) (lmP : P → P → P) (lmQ : Q → Q → Q)
    (h : ∀ a b, f (lmP a b) = lmQ (f a) (f b)) (tri : Half P) :
    (children lmP tri).map (map f) = children lmQ (tri.map f) := by
  cases tri with
  | mk kind a b c => cases kind <;> simp [children, map, h]

@[simp] theorem iterateSubdivide_map (f : P → Q) (lmP : P → P → P) (lmQ : Q → Q → Q)
    (h : ∀ a b, f (lmP a b) = lmQ (f a) (f b)) (roots : List (Half P)) (depth : Nat) :
    (iterateSubdivide lmP roots depth).map (map f) =
      iterateSubdivide lmQ (roots.map (map f)) depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
      simp only [iterateSubdivide, ← ih, List.map_flatMap, List.flatMap_map]
      congr 1
      funext tri
      exact children_map f lmP lmQ h tri

end Half

abbrev ExactHalf := Half Zeta10

/-- A whole P3 tile emitted by exact seam pairing (thin or thick rhombus, or
unmatched boundary half). -/
structure Tile where
  kind : Kind
  vertices : Array Zeta10
  deriving DecidableEq, Repr

@[expose] def Tile.rotate (k : Nat) (tile : Tile) : Tile :=
  ⟨tile.kind, tile.vertices.map (Zeta10.rotate k)⟩

@[expose] def children (tri : ExactHalf) : List ExactHalf :=
  Half.children P2.lineMap tri

@[expose] def wheelHalf (radius : Int) (i : Nat) : ExactHalf :=
  let b := Zeta10.scale (Zeta10.pow Zeta10.zeta i) radius
  let c := Zeta10.scale (Zeta10.pow Zeta10.zeta (i + 1)) radius
  if i % 2 = 0 then ⟨.acute, Zeta10.zero, c, b⟩ else ⟨.acute, Zeta10.zero, b, c⟩

@[expose] def initialWheel (radius : Int) : List ExactHalf :=
  (List.range 10).map (wheelHalf radius)

@[expose] def Half.rotate (k : Nat) (half : ExactHalf) : ExactHalf :=
  half.map (Zeta10.rotate k)

@[expose] def rotatedWheel (k : Nat) (radius : Int) : List ExactHalf :=
  (initialWheel radius).map (Half.rotate k)

@[expose] def subdivide (halves : List ExactHalf) : List ExactHalf :=
  halves.flatMap children

@[expose] def generateHalves (radius : Int) (depth : Nat) : List ExactHalf :=
  Half.iterateSubdivide P2.lineMap (initialWheel radius) depth

@[expose] def generateHalvesRotated (k : Nat) (radius : Int) (depth : Nat) :
    List ExactHalf :=
  Half.iterateSubdivide P2.lineMap (rotatedWheel k radius) depth

theorem generateHalvesRotated_eq_map (k : Nat) (radius : Int) (depth : Nat) :
    generateHalvesRotated k radius depth =
      (generateHalves radius depth).map (Half.rotate k) :=
  (Half.iterateSubdivide_map (Zeta10.rotate k) P2.lineMap P2.lineMap
    (fun a b => (P2.lineMap_rotate k a b).symm) (initialWheel radius) depth).symm

/-- Small trigonometric constants for the `-π/10` shifted P3 Float boundary.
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

@[inline] def toFloatReShifted (x : Zeta10) : Float :=
  if Zeta10.smallForFloat x then
    (floatOfInt x.c0 + floatOfInt x.c1) * cosPiOverTen +
      floatOfInt x.c2 * cosThreePiOverTen
  else
    Zeta10.fixedToFloat ((x.c0 + x.c1) * Zeta10.fixedSin72 +
      x.c2 * Zeta10.fixedSin36)

@[inline] def toFloatImShifted (x : Zeta10) : Float :=
  if Zeta10.smallForFloat x then
    (floatOfInt x.c1 - floatOfInt x.c0) * sinPiOverTen +
      floatOfInt x.c2 * sinThreePiOverTen + floatOfInt x.c3
  else
    Zeta10.fixedToFloat ((x.c1 - x.c0) * Zeta10.fixedCos72 +
      x.c2 * Zeta10.fixedCos36 + x.c3 * Zeta10.conversionScale)

@[expose, inline] def intersectsBox (half : ExactHalf) (box : P2.FloatBox) : Bool :=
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

@[expose] def subdividePruned (halves : List ExactHalf) (box : P2.FloatBox) : List ExactHalf :=
  (subdivide halves).filter (fun half => intersectsBox half box)

@[expose] def generateHalvesPrunedRotated
    (k : Nat) (radius : Int) (depth : Nat) (box : P2.FloatBox) : List ExactHalf :=
  match depth with
  | 0 => rotatedWheel k radius
  | n + 1 => subdividePruned (generateHalvesPrunedRotated k radius n box) box

theorem generateHalvesPrunedRotated_subset (k : Nat) (radius : Int) (depth : Nat)
    (box : P2.FloatBox) :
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

/-! ### Exact P3 seam pairing and proved bucketed merge -/

/-- Exact unordered seam equality, including endpoint reversal. -/
@[expose] def sameSeam (left right : ExactHalf) : Bool :=
  left.kind == right.kind &&
    ((left.b == right.b && left.c == right.c) ||
      (left.b == right.c && left.c == right.b))

@[expose] def partnerCandidates (halves : List ExactHalf) (index : Nat) : List Nat :=
  List.range halves.length |>.filter (fun i =>
    i != index && sameSeam halves[index]! halves[i]!)

@[expose] def uniquePartner (indices : List Nat) : Option Nat :=
  match indices with
  | [index] => some index
  | _ => none

theorem uniquePartner_of_perm {left right : List Nat}
    (h : left.Perm right) : uniquePartner left = uniquePartner right := by
  cases left with
  | nil =>
      have hr : right = [] := List.Perm.eq_nil h.symm
      subst right; rfl
  | cons a tail =>
      cases tail with
      | nil =>
          have hr : right = [a] := List.Perm.eq_singleton h.symm
          subst right; rfl
      | cons b tail =>
          have hlen := h.length_eq
          cases right with
          | nil => simp at hlen
          | cons c rest =>
              cases rest with
              | nil => simp at hlen
              | cons d rest => rfl

@[expose] def partnerIndex (halves : List ExactHalf) (index : Nat) : Option Nat :=
  uniquePartner (partnerCandidates halves index)

@[expose] def mergeHalvesBy
    (halves : List ExactHalf) (partner : Nat → Option Nat) : Array Tile :=
  let values := halves.toArray
  (List.range values.size).filterMap (fun i =>
    match partner i with
    | some j =>
        if i < j then
          let first := values[i]!
          let second := values[j]!
          some ⟨first.kind, #[first.a, first.b, second.a, first.c]⟩
        else
          none
    | none =>
        let half := values[i]!
        some ⟨half.kind, #[half.a, half.b, half.c]⟩)
    |>.toArray

@[expose] def mergeHalvesSpec (halves : List ExactHalf) : Array Tile :=
  mergeHalvesBy halves (partnerIndex halves)

@[inline] def zetaHash (x : Zeta10) : UInt64 :=
  (Int64.ofInt x.c0).toUInt64 * 0x9E3779B97F4A7C15 +
    (Int64.ofInt x.c1).toUInt64 * 0xC2B2AE3D27D4EB4F +
    (Int64.ofInt x.c2).toUInt64 * 0x165667B19E3779F9 +
    (Int64.ofInt x.c3).toUInt64 * 0x27D4EB2F165667C5

def seamHash (half : ExactHalf) : UInt64 := zetaHash half.b + zetaHash half.c

def bucketIndex (size : UInt64) (half : ExactHalf) : Nat :=
  (seamHash half % size).toNat

theorem bucketIndex_lt (size : UInt64) (hsize : size ≠ 0) (half : ExactHalf) :
    bucketIndex size half < size.toNat := by
  unfold bucketIndex
  rw [UInt64.toNat_mod]
  apply Nat.mod_lt
  rcases Nat.eq_zero_or_pos size.toNat with h | h
  · exact absurd (UInt64.toNat_inj.mp (by rw [h]; rfl)) hsize
  · exact h

theorem sameSeam_hash (left right : ExactHalf) (h : sameSeam left right = true) :
    seamHash left = seamHash right := by
  cases left; cases right
  simp [sameSeam, seamHash] at h ⊢
  obtain ⟨_, h⟩ := h
  rcases h with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · subst hb; subst hc; rfl
  · subst hb; subst hc; exact UInt64.add_comm _ _

def buildBuckets (values : Array ExactHalf) (size : UInt64) : Array (List Nat) :=
  (List.range values.size).foldl
    (fun acc i => acc.modify (bucketIndex size values[i]!) (i :: ·))
    (Array.replicate size.toNat [])

def bucketCount (n : Nat) : UInt64 := n.toUInt64 ||| 1

theorem bucketCount_ne_zero (n : Nat) : bucketCount n ≠ 0 := by
  unfold bucketCount
  intro h
  bv_decide

def partnerCandidatesBucket (values : Array ExactHalf) (buckets : Array (List Nat))
    (size : UInt64) (index : Nat) : List Nat :=
  (buckets[bucketIndex size values[index]!]!).filter
    (fun j => j != index && sameSeam values[index]! values[j]!)

def partnerIndexBucket (values : Array ExactHalf) (buckets : Array (List Nat))
    (size : UInt64) (index : Nat) : Option Nat :=
  uniquePartner (partnerCandidatesBucket values buckets size index)

theorem partnerCandidatesBucket_perm_spec (halves : List ExactHalf) (size : UInt64)
    (hsize : size ≠ 0) (index : Nat) :
    (partnerCandidatesBucket halves.toArray
      (buildBuckets halves.toArray size) size index).Perm
      (partnerCandidates halves index) := by
  obtain ⟨_, hb⟩ := P2.bucketFold_generic
    (fun i => bucketIndex size halves.toArray[i]!) size.toNat halves.toArray.size
  have hk := bucketIndex_lt size hsize halves.toArray[index]!
  obtain ⟨hmem, hnd⟩ := hb _ hk
  unfold partnerCandidatesBucket partnerCandidates buildBuckets
  rw [List.perm_ext_iff_of_nodup (hnd.filter _) ((List.nodup_range).filter _)]
  intro j
  simp only [List.mem_filter, List.mem_range, hmem]
  simp only [List.size_toArray, List.getElem!_toArray]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    have hseam : sameSeam halves[index]! halves[j]! = true := by
      simpa using (Bool.and_eq_true_iff.mp h3).2
    unfold bucketIndex
    rw [sameSeam_hash _ _ hseam]

@[expose] def mergeHalves (halves : List ExactHalf) : Array Tile :=
  let values := halves.toArray
  let size := bucketCount values.size
  mergeHalvesBy halves (partnerIndexBucket values (buildBuckets values size) size)

@[expose] def partnerIndexFast (halves : List ExactHalf) (index : Nat) : Option Nat :=
  let values := halves.toArray
  let size := bucketCount values.size
  partnerIndexBucket values (buildBuckets values size) size index

theorem partnerIndexFast_eq_spec (halves : List ExactHalf) (index : Nat) :
    partnerIndexFast halves index = partnerIndex halves index :=
  uniquePartner_of_perm
    (partnerCandidatesBucket_perm_spec halves _ (bucketCount_ne_zero _) index)

theorem mergeHalves_eq_list (halves : List ExactHalf) :
    mergeHalves halves = mergeHalvesBy halves (partnerIndexFast halves) := rfl

theorem mergeHalves_fast_eq_spec (halves : List ExactHalf) :
    mergeHalves halves = mergeHalvesSpec halves := by
  rw [mergeHalves_eq_list]
  unfold mergeHalvesSpec
  congr 1
  funext index
  exact partnerIndexFast_eq_spec halves index

theorem mergeHalvesBy_contains_pair
    (halves : List ExactHalf) (partner : Nat → Option Nat)
    (left right : Nat) (hl : left < halves.length)
    (hr : right < halves.length) (hp : partner left = some right)
    (horder : left < right) :
    ⟨halves[left]!.kind,
      #[halves[left]!.a, halves[left]!.b, halves[right]!.a, halves[left]!.c]⟩ ∈
      mergeHalvesBy halves partner := by
  rw [List.mem_toArray]
  apply List.mem_filterMap.mpr
  refine ⟨left, List.mem_range.mpr ?_, ?_⟩
  · simpa using hl
  · dsimp [mergeHalvesBy]
    simp [hp, horder, hl, hr]

@[expose] def generateTiles (radius : Int) (depth : Nat) : Array Tile :=
  mergeHalves (generateHalves radius depth)

@[expose] def tilesToFloats (tiles : Array Tile) (scale : Float := 1.0) : Array Float := Id.run do
  let mut result := #[]
  for tile in tiles do
    result := result.push (floatOfNat tile.kind.toNat)
    result := result.push (floatOfNat tile.vertices.size)
    for vertex in tile.vertices do
      result := result.push (scale * toFloatReShifted vertex)
      result := result.push (scale * toFloatImShifted vertex)
  return result

private theorem filterMap_congr {α β : Type} (f g : α → Option β) (l : List α)
    (h : ∀ a, a ∈ l → f a = g a) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.filterMap_cons, h a (by simp),
        ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem sameSeam_rotate (k : Nat) (left right : ExactHalf) :
    sameSeam (Half.rotate k left) (Half.rotate k right) = sameSeam left right := by
  simp [sameSeam, Half.rotate, Half.map, P2.rotate_beq]

theorem partnerCandidates_rotate (k : Nat) (halves : List ExactHalf) (index : Nat)
    (hindex : index < halves.length) :
    partnerCandidates (halves.map (Half.rotate k)) index =
      partnerCandidates halves index := by
  unfold partnerCandidates
  simp only [List.length_map]
  apply List.filter_congr
  intro i hi
  have hi' : i < halves.length := List.mem_range.mp hi
  simp [getElem!_pos, hindex, hi', sameSeam_rotate]

theorem partnerIndex_rotate (k : Nat) (halves : List ExactHalf) (index : Nat)
    (hindex : index < halves.length) :
    partnerIndex (halves.map (Half.rotate k)) index = partnerIndex halves index := by
  unfold partnerIndex
  rw [partnerCandidates_rotate k halves index hindex]

theorem partnerIndex_lt (halves : List ExactHalf) (index j : Nat)
    (h : partnerIndex halves index = some j) : j < halves.length := by
  unfold partnerIndex uniquePartner at h
  generalize hc : partnerCandidates halves index = c at h
  match c, h, hc with
  | [i], h, hc =>
      have hji : i = j := by simpa using h
      subst hji
      have hmem : i ∈ partnerCandidates halves index := by rw [hc]; simp
      unfold partnerCandidates at hmem
      exact List.mem_range.mp (List.mem_filter.mp hmem).1
  | [], h, _ => simp at h
  | _ :: _ :: _, h, _ => simp at h

theorem mergeHalvesSpec_rotate (k : Nat) (halves : List ExactHalf) :
    mergeHalvesSpec (halves.map (Half.rotate k)) =
      (mergeHalvesSpec halves).map (Tile.rotate k) := by
  unfold mergeHalvesSpec mergeHalvesBy
  simp only [List.size_toArray, List.length_map, List.map_toArray, List.map_filterMap]
  congr 1
  apply filterMap_congr
  intro i hi
  have hi' : i < halves.length := List.mem_range.mp hi
  rw [partnerIndex_rotate k halves i hi']
  cases hp : partnerIndex halves i with
  | none => simp [Tile.rotate, Half.rotate, Half.map, getElem!_pos, hi']
  | some j =>
      have hj := partnerIndex_lt halves i j hp
      by_cases hij : i < j
      · simp [Tile.rotate, Half.rotate, Half.map, getElem!_pos, hi', hj, hij]
      · simp [hij]

theorem mergeHalves_rotate (k : Nat) (halves : List ExactHalf) :
    mergeHalves (halves.map (Half.rotate k)) =
      (mergeHalves halves).map (Tile.rotate k) := by
  rw [mergeHalves_fast_eq_spec, mergeHalves_fast_eq_spec]
  exact mergeHalvesSpec_rotate k halves

theorem mergeHalves_generateHalvesRotated (k : Nat) (radius : Int) (depth : Nat) :
    mergeHalves (generateHalvesRotated k radius depth) =
      (generateTiles radius depth).map (Tile.rotate k) := by
  rw [generateHalvesRotated_eq_map, mergeHalves_rotate]
  rfl

end TessellaExact.P3
