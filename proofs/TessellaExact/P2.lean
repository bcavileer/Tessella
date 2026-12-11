module

public import TessellaExact.Zeta10
import Std.Tactic.BVDecide

/-!
# Exact P2 generator

This is the thinnest executable Penrose slice. It starts from a unit-style
fivefold wheel in `ℤ[ζ₁₀]`, subdivides with the exact inverse golden ratio and
merges exact seam pairs. Rotation and host Float output remain boundary
concerns.
-/

public section

namespace TessellaExact.P2

/-- Whether a P2 half-triangle belongs to a kite or a dart. -/
inductive Kind where
  | kite
  | dart
  deriving DecidableEq, Repr, Inhabited

namespace Kind

@[expose, inline] def toBool : Kind → Bool
  | .kite => false
  | .dart => true

@[expose, inline] def ofBool : Bool → Kind
  | false => .kite
  | true => .dart

@[expose, inline] def toNat : Kind → Nat
  | .kite => 0
  | .dart => 1

@[simp] theorem toBool_ofBool (b : Bool) : (ofBool b).toBool = b := by
  cases b <;> rfl

@[simp] theorem ofBool_toBool (k : Kind) : ofBool k.toBool = k := by
  cases k <;> rfl

theorem toBool_injective {a b : Kind} (h : a.toBool = b.toBool) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

end Kind

/-- A P2 half-triangle over any point carrier `P`. -/
structure Half (P : Type) where
  kind : Kind
  a : P
  b : P
  c : P
  deriving DecidableEq, Repr, Inhabited

namespace Half

@[expose, inline] def map (f : P → Q) (h : Half P) : Half Q :=
  ⟨h.kind, f h.a, f h.b, f h.c⟩

@[simp] theorem map_id (h : Half P) : h.map id = h := rfl

@[simp] theorem map_map (f : P → Q) (g : Q → R) (h : Half P) :
    (h.map f).map g = h.map (g ∘ f) := rfl

/-- The two P2 Robinson subdivision branches over any interpolation `lm`. -/
@[expose, inline] def children (lm : P → P → P) (tri : Half P) : List (Half P) :=
  match tri.kind with
  | .kite =>
      let q := lm tri.a tri.b
      let r := lm tri.b tri.c
      [⟨.dart, r, q, tri.b⟩, ⟨.kite, q, tri.a, r⟩, ⟨.kite, tri.c, tri.a, r⟩]
  | .dart =>
      let p := lm tri.c tri.a
      [⟨.dart, tri.b, p, tri.a⟩, ⟨.kite, p, tri.c, tri.b⟩]

/-- Iterate P2 subdivision `depth` times from a list of root halves. -/
@[expose] def iterateSubdivide (lm : P → P → P) (roots : List (Half P)) :
    Nat → List (Half P)
  | 0 => roots
  | n + 1 => (iterateSubdivide lm roots n).flatMap (children lm)

/-- Universal naturality of P2 subdivision under any map preserving `lm`. -/
@[simp] theorem children_map (f : P → Q) (lmP : P → P → P) (lmQ : Q → Q → Q)
    (h : ∀ a b, f (lmP a b) = lmQ (f a) (f b)) (tri : Half P) :
    (children lmP tri).map (map f) = children lmQ (tri.map f) := by
  cases tri with
  | mk kind a b c => cases kind <;> simp [children, map, h]

/-- Universal naturality of iterated P2 subdivision. -/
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

/-- Exact `ℤ[ζ₁₀]` P2 half-triangle. -/
abbrev ExactHalf := Half Zeta10

/-- A whole tile emitted by exact seam pairing. -/
structure Tile where
  /-- Stable kite/dart color index. -/
  kind : Kind
  vertices : Array Zeta10
  deriving DecidableEq, Repr

/-- Axis-aligned host-space box used for the pruning prototype. -/
structure FloatBox where
  minX : Float
  minY : Float
  maxX : Float
  maxY : Float

/-- The exact inverse golden ratio in `ℤ[ζ₁₀]`. -/
@[expose] def inverseGoldenRatio : Zeta10 :=
  Zeta10.zeta + Zeta10.pow Zeta10.zeta 9 - Zeta10.one

/-- The inverse golden ratio has the reduced executable coefficients. -/
theorem inverseGoldenRatio_coeffs :
    inverseGoldenRatio = ⟨0, 0, 1, -1⟩ := by
  rfl

/-- Interpolate on an exact cyclotomic segment. -/
@[expose, inline] def lineMap (a b : Zeta10) : Zeta10 :=
  let d0 := b.c0 - a.c0
  let d1 := b.c1 - a.c1
  let d2 := b.c2 - a.c2
  let d3 := b.c3 - a.c3
  ⟨a.c0 + d1 - d3,
    a.c1 - d1 + d2 + d3,
    a.c2 + d0 + d1 - d2,
    a.c3 - d0 + d2⟩

/-- The two exact P2 substitution branches. -/
@[expose] def children (tri : ExactHalf) : List ExactHalf :=
  Half.children lineMap tri

/- An exact seed at one of the five wheel axes. -/
@[expose] def wheelHalf (radius : Int) (i : Nat) (positive : Bool) : ExactHalf :=
  let axis := Zeta10.scale (Zeta10.pow Zeta10.zeta (2 * i)) radius
  if positive then
    ⟨.kite, axis, Zeta10.zero, axis * Zeta10.zeta⟩
  else
    ⟨.kite, axis, Zeta10.zero, axis * Zeta10.pow Zeta10.zeta 9⟩

/-- Rotate a half by `k` steps of 36° (multiplication by `ζ₁₀ ^ k`). -/
@[expose] def Half.rotate (k : Nat) (half : ExactHalf) : ExactHalf :=
  half.map (Zeta10.rotate k)

/-- Rotate a whole tile by `k` steps of 36°. -/
@[expose] def Tile.rotate (k : Nat) (tile : Tile) : Tile :=
  ⟨tile.kind, tile.vertices.map (Zeta10.rotate k)⟩

/-- An integer-scaled, unrotated P2 wheel. -/
@[expose] def initialWheel (radius : Int) : List ExactHalf :=
  [wheelHalf radius 0 false, wheelHalf radius 0 true,
    wheelHalf radius 1 false, wheelHalf radius 1 true,
    wheelHalf radius 2 false, wheelHalf radius 2 true,
    wheelHalf radius 3 false, wheelHalf radius 3 true,
    wheelHalf radius 4 false, wheelHalf radius 4 true]

/-- One exact finite subdivision level. -/
@[expose] def subdivide (halves : List ExactHalf) : List ExactHalf :=
  halves.flatMap children

/-- Subdivide a finite P2 patch by an exact natural depth. -/
@[expose] def generateHalves (radius : Int) (depth : Nat) : List ExactHalf :=
  Half.iterateSubdivide lineMap (initialWheel radius) depth

/-- Test a half's float bounding box against a pruning box. -/
@[expose, inline] def intersectsBox (half : ExactHalf) (box : FloatBox) : Bool :=
  let aX := half.a.toFloatRe
  let aY := half.a.toFloatIm
  let bX := half.b.toFloatRe
  let bY := half.b.toFloatIm
  let cX := half.c.toFloatRe
  let cY := half.c.toFloatIm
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

/-- Exact unordered seam equality, including endpoint reversal. -/
@[expose] def sameSeam (left right : ExactHalf) : Bool :=
  left.kind == right.kind &&
    ((left.b == right.b && left.c == right.c) ||
      (left.b == right.c && left.c == right.b))

/-- Find the unique partner of one exact half. -/
@[expose] def partnerCandidates (halves : List ExactHalf) (index : Nat) : List Nat :=
  List.range halves.length |>.filter (fun i =>
    i != index && sameSeam halves[index]! halves[i]!)

@[expose] def partnerIndex (halves : List ExactHalf) (index : Nat) : Option Nat :=
  let matchedIndices := partnerCandidates halves index
  match matchedIndices with
  | [i] => some i
  | _ => none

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

/-- Specification merge using direct partner scans. -/
@[expose] def mergeHalvesSpec (halves : List ExactHalf) : Array Tile :=
  mergeHalvesBy halves (partnerIndex halves)

def uniquePartner (indices : List Nat) : Option Nat :=
  match indices with
  | [index] => some index
  | _ => none

theorem uniquePartner_of_perm {left right : List Nat}
    (h : left.Perm right) : uniquePartner left = uniquePartner right := by
  cases left with
  | nil =>
      have hr : right = [] := List.Perm.eq_nil h.symm
      subst right
      rfl
  | cons a tail =>
      cases tail with
      | nil =>
          have hr : right = [a] := List.Perm.eq_singleton h.symm
          subst right
          rfl
      | cons b tail =>
          have hlen := h.length_eq
          cases right with
          | nil => simp at hlen
          | cons c rest =>
              cases rest with
              | nil => simp at hlen
              | cons d rest =>
                  rfl

theorem list_eq_singleton_of_nodup {list : List Nat} {value : Nat}
    (hnodup : list.Nodup) (hvalue : value ∈ list)
    (hall : ∀ x ∈ list, x = value) : list = [value] := by
  cases list with
  | nil => exact (List.not_mem_nil hvalue).elim
  | cons head tail =>
      have hhead : head = value := hall head (by simp)
      subst head
      cases tail with
      | nil => rfl
      | cons next rest =>
          have hnext : next ∈ value :: next :: rest := by simp
          have hnext' : next = value := hall next (by simp)
          have hdup : value ∈ next :: rest := by simp [hnext'.symm]
          obtain ⟨hnot, _⟩ := List.nodup_cons.mp hnodup
          exact (hnot hdup).elim

/-- A cheap hash of an exact point: a multiply-add of its coefficients taken as
64-bit integers (wrapping for huge ones). Equal points hash equal, which is all
the merge's correctness needs. -/
@[inline] def zetaHash (x : Zeta10) : UInt64 :=
  (Int64.ofInt x.c0).toUInt64 * 0x9E3779B97F4A7C15 +
    (Int64.ofInt x.c1).toUInt64 * 0xC2B2AE3D27D4EB4F +
    (Int64.ofInt x.c2).toUInt64 * 0x165667B19E3779F9 +
    (Int64.ofInt x.c3).toUInt64 * 0x27D4EB2F165667C5

/-- Orientation-independent hash of a half's seam: reversing the seam gives the
same value, so both halves of a pair land in one bucket. -/
def seamHash (half : ExactHalf) : UInt64 := zetaHash half.b + zetaHash half.c

def bucketIndex (size : UInt64) (half : ExactHalf) : Nat :=
  (seamHash half % size).toNat

theorem bucketIndex_lt (size : UInt64) (hsize : size ≠ 0) (half : ExactHalf) :
    bucketIndex size half < size.toNat := by
  unfold bucketIndex
  rw [UInt64.toNat_mod]
  apply Nat.mod_lt
  have : 0 < size.toNat := by
    rcases Nat.eq_zero_or_pos size.toNat with h | h
    · exact absurd (UInt64.toNat_inj.mp (by rw [h]; rfl)) hsize
    · exact h
  exact this

theorem sameSeam_hash (left right : ExactHalf) (h : sameSeam left right = true) :
    seamHash left = seamHash right := by
  cases left; cases right
  simp [sameSeam, seamHash] at h ⊢
  obtain ⟨_, h⟩ := h
  rcases h with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · subst hb; subst hc; rfl
  · subst hb; subst hc; exact UInt64.add_comm _ _

/-- Bucket every index by its seam hash; each bucket is built in one pass. -/
def buildBuckets (values : Array ExactHalf) (size : UInt64) : Array (List Nat) :=
  (List.range values.size).foldl
    (fun acc i => acc.modify (bucketIndex size values[i]!) (i :: ·))
    (Array.replicate size.toNat [])

theorem get_modify (acc : Array (List Nat)) (i k : Nat) (f : List Nat → List Nat)
    (hk : k < acc.size) :
    (acc.modify i f)[k]! = if i = k then f acc[k]! else acc[k]! := by
  have hk' : k < (acc.modify i f).size := by simpa using hk
  simp [getElem!_pos, hk, Array.getElem_modify]

/-- The bucket invariant, for any index function: the hash arithmetic stays
opaque, so the kernel never has to unfold it. -/
theorem bucketFold_generic (f : Nat → Nat) (size m : Nat) :
    let acc := (List.range m).foldl
      (fun acc i => acc.modify (f i) (i :: ·))
      (Array.replicate size ([] : List Nat))
    acc.size = size ∧ ∀ k, k < size →
      (∀ j, j ∈ acc[k]! ↔ (j < m ∧ f j = k)) ∧ (acc[k]!).Nodup := by
  induction m with
  | zero =>
      simp only [List.range_zero, List.foldl_nil, Array.size_replicate, true_and]
      intro k hk
      rw [getElem!_pos _ _ (by simpa using hk)]
      simp
  | succ m ih =>
      obtain ⟨hs, hmem⟩ := ih
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      generalize hacc : (List.range m).foldl _ _ = acc at hs hmem ⊢
      refine ⟨by simp [hs], ?_⟩
      intro k hk
      obtain ⟨hmk, hnd⟩ := hmem k hk
      rw [get_modify _ _ _ _ (by omega)]
      by_cases hkm : f m = k
      · simp only [hkm, ite_true]
        refine ⟨fun j => ?_, ?_⟩
        · simp only [List.mem_cons, hmk]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨by omega, hkm⟩
            · exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            by_cases hj : j = m
            · exact Or.inl hj
            · exact Or.inr ⟨by omega, h2⟩
        · exact List.nodup_cons.mpr ⟨fun h => by have := ((hmk m).mp h).1; omega, hnd⟩
      · simp only [hkm, ite_false]
        refine ⟨fun j => ?_, hnd⟩
        rw [hmk]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          have : j ≠ m := by rintro rfl; exact hkm h2
          exact ⟨by omega, h2⟩

theorem buildBuckets_fold (values : Array ExactHalf) (size : UInt64)
    (m : Nat) :
    let acc := (List.range m).foldl
      (fun acc i => acc.modify (bucketIndex size values[i]!) (i :: ·))
      (Array.replicate size.toNat ([] : List Nat))
    acc.size = size.toNat ∧ ∀ k, k < size.toNat →
      (∀ j, j ∈ acc[k]! ↔ (j < m ∧ bucketIndex size values[j]! = k)) ∧
      (acc[k]!).Nodup :=
  bucketFold_generic (fun i => bucketIndex size values[i]!) size.toNat m

def bucketCount (n : Nat) : UInt64 := n.toUInt64 ||| 1

theorem bucketCount_ne_zero (n : Nat) : bucketCount n ≠ 0 := by
  unfold bucketCount
  intro h
  bv_decide

/-- Candidate partners of one half: the same-seam entries of its bucket. -/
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
  obtain ⟨hs, hb⟩ := buildBuckets_fold halves.toArray size halves.toArray.size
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

private theorem filterMap_congr {α β : Type} (f g : α → Option β) (l : List α)
    (h : ∀ a, a ∈ l → f a = g a) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.filterMap_cons, h a (by simp),
        ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem mergeHalvesBy_congr (halves : List ExactHalf) (p q : Nat → Option Nat)
    (h : ∀ i, i < halves.length → p i = q i) :
    mergeHalvesBy halves p = mergeHalvesBy halves q := by
  unfold mergeHalvesBy
  simp only []
  congr 1
  apply filterMap_congr
  intro i hi
  have hi' : i < halves.length := by simpa using List.mem_range.mp hi
  simp only [h i hi']

/-- Fast exact merge: pair halves through hash buckets of their seams. It equals
the direct-scan specification (`mergeHalves_fast_eq_spec`). -/
@[expose] def mergeHalves (halves : List ExactHalf) : Array Tile :=
  let values := halves.toArray
  let size := bucketCount values.size
  mergeHalvesBy halves (partnerIndexBucket values (buildBuckets values size) size)

/-- The bucketed partner of one half in a patch, with the buckets built from the
whole patch. -/
@[expose] def partnerIndexFast (halves : List ExactHalf) (index : Nat) : Option Nat :=
  let values := halves.toArray
  let size := bucketCount values.size
  partnerIndexBucket values (buildBuckets values size) size index

theorem partnerIndexFast_eq_spec (halves : List ExactHalf) (index : Nat) :
    partnerIndexFast halves index = partnerIndex halves index := by
  change uniquePartner _ = uniquePartner (partnerCandidates halves index)
  exact uniquePartner_of_perm
    (partnerCandidatesBucket_perm_spec halves _ (bucketCount_ne_zero _) index)

/-- `mergeHalves` shares one bucket table across all halves; this is the same
merge written with the per-half partner function the proofs use. -/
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

/-- Exact whole-tile P2 output for a finite unit-oriented patch. -/
@[expose] def generateTiles (radius : Int) (depth : Nat) : Array Tile :=
  mergeHalves (generateHalves radius depth)

/-- Flatten exact P2 tiles into `[kind, vertexCount, x, y, ...]` Float records.
`kind` is `0` for a kite and `1` for a dart. Exact coordinates are mapped into
host space as `scale * rotation * z`; this Float conversion is the only place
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
      let re := vertex.toFloatRe
      let im := vertex.toFloatIm
      result := result.push (scale * (cosine * re - sine * im))
      result := result.push (scale * (sine * re + cosine * im))
  return result

/-- The bounded exact P2 host payload for the first prototype. -/
@[expose] def generateFloats (radius : Int) (depth : Nat) : Array Float :=
  tilesToFloats (generateTiles radius depth)

/-- Exact P2 output after production-shaped per-level pruning. The pruning box
is in exact (unit-radius) coordinates; `scale` and `rotation` map the output to
host space. -/
@[expose] def generateFloatsPruned
    (radius : Int) (depth : Nat) (box : FloatBox)
    (scale : Float := 1.0) (rotation : Float := 0.0) : Array Float :=
  tilesToFloats (mergeHalves (generateHalvesPruned radius depth box)) scale rotation


/-! ### Rotation

Rotating by `ζ₁₀ ^ k` is exact: it commutes with subdivision and with seam
pairing, so a rotated patch is the rotation of the unrotated one and the
rotation never needs to be a Float. -/

theorem lineMap_rotateStep (a b : Zeta10) :
    lineMap (Zeta10.rotateStep a) (Zeta10.rotateStep b) =
      Zeta10.rotateStep (lineMap a b) := by
  cases a
  cases b
  simp only [lineMap, Zeta10.rotateStep, Zeta10.mk.injEq]
  omega

theorem lineMap_rotate (k : Nat) (a b : Zeta10) :
    lineMap (Zeta10.rotate k a) (Zeta10.rotate k b) =
      Zeta10.rotate k (lineMap a b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [Zeta10.rotate]
      rw [lineMap_rotateStep, ih]

theorem children_rotate (k : Nat) (tri : ExactHalf) :
    children (Half.rotate k tri) = (children tri).map (Half.rotate k) :=
  (Half.children_map (Zeta10.rotate k) lineMap lineMap
    (fun a b => (lineMap_rotate k a b).symm) tri).symm

theorem subdivide_rotate (k : Nat) (halves : List ExactHalf) :
    subdivide (halves.map (Half.rotate k)) =
      (subdivide halves).map (Half.rotate k) := by
  simp [subdivide, List.flatMap_map, List.map_flatMap, children_rotate]

/-- The wheel rotated by `k` steps of 36°. -/
@[expose] def rotatedWheel (k : Nat) (radius : Int) : List ExactHalf :=
  (initialWheel radius).map (Half.rotate k)

/-- Unpruned generation from a rotated wheel. -/
@[expose] def generateHalvesRotated (k : Nat) (radius : Int) (depth : Nat) :
    List ExactHalf :=
  Half.iterateSubdivide lineMap (rotatedWheel k radius) depth

theorem generateHalvesRotated_eq_map (k : Nat) (radius : Int) (depth : Nat) :
    generateHalvesRotated k radius depth =
      (generateHalves radius depth).map (Half.rotate k) :=
  (Half.iterateSubdivide_map (Zeta10.rotate k) lineMap lineMap
    (fun a b => (lineMap_rotate k a b).symm) (initialWheel radius) depth).symm

/-- Pruned generation from a rotated wheel. The pruning box is in host space,
so no rotation is applied to it. -/
@[expose] def generateHalvesPrunedRotated
    (k : Nat) (radius : Int) (depth : Nat) (box : FloatBox) : List ExactHalf :=
  match depth with
  | 0 => rotatedWheel k radius
  | n + 1 => subdividePruned (generateHalvesPrunedRotated k radius n box) box

theorem subdivide_mono {left right : List ExactHalf} (h : ∀ x, x ∈ left → x ∈ right) :
    ∀ x, x ∈ subdivide left → x ∈ subdivide right := by
  intro x hx
  simp only [subdivide, List.mem_flatMap] at hx ⊢
  obtain ⟨y, hy, hxy⟩ := hx
  exact ⟨y, h y hy, hxy⟩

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

theorem rotate_beq (k : Nat) (x y : Zeta10) :
    (Zeta10.rotate k x == Zeta10.rotate k y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨Zeta10.rotate_injective k, fun h => h ▸ rfl⟩

theorem sameSeam_rotate (k : Nat) (left right : ExactHalf) :
    sameSeam (Half.rotate k left) (Half.rotate k right) = sameSeam left right := by
  simp [sameSeam, Half.rotate, Half.map, rotate_beq]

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
  unfold partnerIndex at h
  simp only at h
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

/-- Rotation commutes with exact seam pairing. -/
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

/-- Rotation commutes with the fast merge too. -/
theorem mergeHalves_rotate (k : Nat) (halves : List ExactHalf) :
    mergeHalves (halves.map (Half.rotate k)) =
      (mergeHalves halves).map (Tile.rotate k) := by
  rw [mergeHalves_fast_eq_spec, mergeHalves_fast_eq_spec]
  exact mergeHalvesSpec_rotate k halves

/-- Tiles of a rotated wheel are the rotated tiles of the unrotated wheel. -/
theorem mergeHalves_generateHalvesRotated (k : Nat) (radius : Int) (depth : Nat) :
    mergeHalves (generateHalvesRotated k radius depth) =
      (generateTiles radius depth).map (Tile.rotate k) := by
  rw [generateHalvesRotated_eq_map, mergeHalves_rotate]
  rfl


end TessellaExact.P2
