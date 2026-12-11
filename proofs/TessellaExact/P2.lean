module

public import TessellaExact.Zeta10
public import Std.Data.HashMap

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

/-- Axis-aligned host-space box used for the pruning prototype. -/
structure FloatBox where
  minX : Float
  minY : Float
  maxX : Float
  maxY : Float

/-- Canonical unordered seam key used by the fast exact merge. -/
structure SeamKey where
  kind : Bool
  tail : Zeta10
  head : Zeta10
  deriving DecidableEq, Repr, Inhabited, Ord

instance : BEq SeamKey where
  beq x y := x.kind == y.kind && x.tail == y.tail && x.head == y.head

instance : Hashable SeamKey where
  hash key := mixHash (hash key.kind)
    (mixHash (hash key.tail) (hash key.head))

instance : EquivBEq SeamKey where
  symm {a b} h := by
    change (a.kind == b.kind && a.tail == b.tail &&
      a.head == b.head) = true at h
    change (b.kind == a.kind && b.tail == a.tail &&
      b.head == a.head) = true
    simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
    rcases h with ⟨⟨h0, h1⟩, h2⟩
    exact ⟨⟨h0.symm, h1.symm⟩, h2.symm⟩
  trans {a b c} hab hbc := by
    change (a.kind == b.kind && a.tail == b.tail &&
      a.head == b.head) = true at hab
    change (b.kind == c.kind && b.tail == c.tail &&
      b.head == c.head) = true at hbc
    change (a.kind == c.kind && a.tail == c.tail &&
      a.head == c.head) = true
    simp only [Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
    rcases hab with ⟨⟨h0, h1⟩, h2⟩
    rcases hbc with ⟨⟨k0, k1⟩, k2⟩
    exact ⟨⟨h0.trans k0, h1.trans k1⟩, h2.trans k2⟩
  rfl {a} := by
    change (a.kind == a.kind && a.tail == a.tail &&
      a.head == a.head) = true
    simp

instance : LawfulBEq SeamKey where
  rfl {a} := by
    change (a.kind == a.kind && a.tail == a.tail &&
      a.head == a.head) = true
    simp
  eq_of_beq {a b} h := by
    change (a.kind == b.kind && a.tail == b.tail &&
      a.head == b.head) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨h0, h1⟩, h2⟩
    cases a
    cases b
    simp_all

instance : LawfulHashable SeamKey where
  hash_eq a b h := by
    change (a.kind == b.kind && a.tail == b.tail &&
      a.head == b.head) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨h0, h1⟩, h2⟩
    have hkind : a.kind = b.kind := by simpa [beq_iff_eq] using h0
    change mixHash (hash a.kind) (mixHash (hash a.tail) (hash a.head)) =
      mixHash (hash b.kind) (mixHash (hash b.tail) (hash b.head))
    rw [hkind, h1, h2]

/-- Order-independent exact seam key. -/
@[expose] def seamKey (half : Half) : SeamKey :=
  ⟨half.kind, half.b, half.c⟩

@[expose] def reverseSeamKey (half : Half) : SeamKey :=
  ⟨half.kind, half.c, half.b⟩

@[expose] def seamIndices
    (buckets : Std.HashMap SeamKey (List Nat)) (half : Half) : List Nat :=
  let direct := (buckets.get? (seamKey half)).getD []
  if half.b == half.c then direct else
    direct ++ (buckets.get? (reverseSeamKey half)).getD []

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
  [wheelHalf radius 0 false, wheelHalf radius 0 true,
    wheelHalf radius 1 false, wheelHalf radius 1 true,
    wheelHalf radius 2 false, wheelHalf radius 2 true,
    wheelHalf radius 3 false, wheelHalf radius 3 true,
    wheelHalf radius 4 false, wheelHalf radius 4 true]

/-- One exact finite subdivision level. -/
@[expose] def subdivide (halves : List Half) : List Half :=
  halves.flatMap children

/-- Subdivide a finite P2 patch by an exact natural depth. -/
@[expose] def generateHalves (radius : Int) (depth : Nat) : List Half :=
  match depth with
  | 0 => initialWheel radius
  | n + 1 => subdivide (generateHalves radius n)

/-- Test a half's float bounding box against a pruning box. -/
@[expose, inline] def intersectsBox (half : Half) (box : FloatBox) : Bool :=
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
@[expose] def subdividePruned (halves : List Half) (box : FloatBox) : List Half :=
  (subdivide halves).filter (fun half => intersectsBox half box)

/-- Generate a finite P2 half patch against a retained padded box. -/
@[expose] def generateHalvesPruned
    (radius : Int) (depth : Nat) (box : FloatBox) : List Half :=
  match depth with
  | 0 => initialWheel radius
  | n + 1 => subdividePruned (generateHalvesPruned radius n box) box

/-- Exact unordered seam equality, including endpoint reversal. -/
@[expose] def sameSeam (left right : Half) : Bool :=
  left.kind == right.kind &&
    ((left.b == right.b && left.c == right.c) ||
      (left.b == right.c && left.c == right.b))

theorem sameSeam_iff_seamKeys (left right : Half) :
    sameSeam left right = true ↔
      seamKey left = seamKey right ∨ seamKey left = reverseSeamKey right := by
  cases left
  cases right
  simp [sameSeam, seamKey, reverseSeamKey]
  constructor
  · intro ⟨hk, h⟩
    rcases h with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · exact Or.inl ⟨hk, hb, hc⟩
    · exact Or.inr ⟨hk, hb, hc⟩
  · intro h
    rcases h with ⟨hk, hb, hc⟩ | ⟨hk, hb, hc⟩
    · exact ⟨hk, Or.inl ⟨hb, hc⟩⟩
    · exact ⟨hk, Or.inr ⟨hb, hc⟩⟩

theorem seamKey_filters_disjoint (half other : Half)
    (hne : half.b ≠ half.c)
    (hforward : seamKey half = seamKey other)
    (hreverse : seamKey half = reverseSeamKey other) : False := by
  have hb : half.b = other.b := congrArg SeamKey.tail hforward
  have hc : half.c = other.c := congrArg SeamKey.head hforward
  have hb' : half.b = other.c := congrArg SeamKey.tail hreverse
  have hc' : half.c = other.b := congrArg SeamKey.head hreverse
  exact hne (hb'.trans hc.symm)

theorem perm_cons_append {α : Type} (a : α) (left right : List α) :
    (a :: (left ++ right)).Perm (left ++ a :: right) := by
  induction left with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
      exact List.Perm.trans (List.Perm.swap x a (xs ++ right))
        (List.Perm.cons x ih)

theorem filter_or_perm_append {α : Type} (l : List α)
    (p q : α → Bool) (hdisjoint : ∀ a, p a = true → q a = true → False) :
    l.filter (fun a => p a || q a) |>.Perm
      (l.filter p ++ l.filter q) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      cases hp : p a <;> cases hq : q a
      · simpa [hp, hq] using ih
      · simpa [hp, hq] using List.Perm.trans
          (List.Perm.cons a ih)
          (perm_cons_append a (rest.filter p) (rest.filter q))
      · simpa [hp, hq] using List.Perm.cons a ih
      · exact (hdisjoint a hp hq).elim

/-- Find the unique partner of one exact half. -/
@[expose] def partnerCandidates (halves : List Half) (index : Nat) : List Nat :=
  List.range halves.length |>.filter (fun i =>
    i != index && sameSeam halves[index]! halves[i]!)

@[expose] def partnerIndex (halves : List Half) (index : Nat) : Option Nat :=
  let matchedIndices := partnerCandidates halves index
  match matchedIndices with
  | [i] => some i
  | _ => none

@[expose] def mergeHalvesBy
    (halves : List Half) (partner : Nat → Option Nat) : Array Tile :=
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
@[expose] def mergeHalvesSpec (halves : List Half) : Array Tile :=
  mergeHalvesBy halves (partnerIndex halves)

/-- Build exact seam buckets in expected linear hash-map time. -/
@[expose] def seamBucketsThrough
    (values : Array Half) (count : Nat) :
    Std.HashMap SeamKey (List Nat) :=
  (List.range count).foldl
    (fun buckets index =>
      let key := seamKey values[index]!
      let indices := (buckets.get? key).getD []
      buckets.insert key (index :: indices))
    (Std.HashMap.emptyWithCapacity (capacity := 8))

@[expose] def seamBuckets
    (halves : List Half) : Std.HashMap SeamKey (List Nat) :=
  let values := halves.toArray
  seamBucketsThrough values values.size

def matchingIndicesThrough
    (values : Array Half) (key : SeamKey) (count : Nat) : List Nat :=
  (((List.range count).filter
    (fun index => seamKey values[index]! == key)).reverse)

theorem seamBucketsThrough_getD
    (values : Array Half) (count : Nat) (key : SeamKey) :
    ((seamBucketsThrough values count).get? key).getD [] =
      matchingIndicesThrough values key count := by
  induction count with
  | zero =>
      simp [seamBucketsThrough, matchingIndicesThrough]
  | succ count ih =>
      rw [seamBucketsThrough, List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      change (((seamBucketsThrough values count).insert
        (seamKey values[count]!)
        (count :: ((seamBucketsThrough values count).get?
          (seamKey values[count]!)).getD [])).get? key).getD [] = _
      rw [Std.HashMap.get?_insert]
      split
      · have he : seamKey values[count]! = key := beq_iff_eq.mp ‹_›
        subst key
        simpa [matchingIndicesThrough, List.range_succ] using ih
      ·
        have hne : (seamKey values[count]! == key) = false := by
          have hneq : seamKey values[count]! ≠ key :=
            fun heq => ‹¬ (seamKey values[count]! == key) = true›
              (beq_iff_eq.mpr heq)
          exact Bool.eq_false_of_ne_true (fun h => hneq (beq_iff_eq.mp h))
        simpa [matchingIndicesThrough, List.range_succ, hne] using ih

theorem sameSeam_pred_eq_keys (left other : Half) :
    sameSeam left other =
      ((seamKey left == seamKey other) ||
        (seamKey left == reverseSeamKey other)) := by
  rw [Bool.eq_iff_iff, sameSeam_iff_seamKeys]
  simp only [Bool.or_eq_true, beq_iff_eq]

theorem seamKey_beq_comm (left right : Half) :
    (seamKey left == seamKey right) =
      (seamKey right == seamKey left) := by
  apply Bool.eq_iff_iff.mpr
  constructor <;> intro h
  · exact PartialEquivBEq.symm h
  · exact PartialEquivBEq.symm h

theorem reverseSeamKey_beq_comm (left right : Half) :
    (seamKey left == reverseSeamKey right) =
      (seamKey right == reverseSeamKey left) := by
  apply Bool.eq_iff_iff.mpr
  constructor <;> intro h
  · apply beq_iff_eq.mpr
    have he := beq_iff_eq.mp h
    cases left
    cases right
    cases he
    rfl
  · apply beq_iff_eq.mpr
    have he := beq_iff_eq.mp h
    cases left
    cases right
    cases he
    rfl

/-- Fast exact merge using constant-time array access and hash-map buckets. -/
@[expose] def partnerCandidatesFast
    (halves : List Half) (buckets : Std.HashMap SeamKey (List Nat))
    (index : Nat) : List Nat :=
  seamIndices buckets halves[index]!
    |>.filter (fun other => other != index)

theorem partnerCandidatesFast_perm_spec
    (halves : List Half) (index : Nat) :
    (partnerCandidatesFast halves (seamBuckets halves) index).Perm
      (partnerCandidates halves index) := by
  let values := halves.toArray
  let half := halves[index]!
  let forward := fun i : Nat => seamKey half == seamKey values[i]!
  let reverse := fun i : Nat => seamKey half == reverseSeamKey values[i]!
  let keep := fun i : Nat => i != index
  have hd : values.size = halves.length := by simp [values]
  have hvalues (i : Nat) (hi : i < values.size) : values[i]! = halves[i]! := by
    simp [values, hi]
  have hbucket (key : SeamKey) :
      ((seamBuckets halves).get? key).getD [] =
        matchingIndicesThrough values key values.size := by
    simpa [seamBuckets, values] using
      seamBucketsThrough_getD values values.size key
  have hforwardPerm :
      (matchingIndicesThrough values (seamKey half) values.size).Perm
        ((List.range values.size).filter forward) := by
    have hfilter :
        List.filter
            (fun i => seamKey values[i]! == seamKey half)
            (List.range values.size) =
          List.filter forward (List.range values.size) := by
      apply List.filter_congr
      intro i hi
      simpa [forward] using seamKey_beq_comm values[i]! half
    simpa [matchingIndicesThrough, hfilter] using
      List.reverse_perm
        ((List.range values.size).filter
          (fun i => seamKey values[i]! == seamKey half))
  have hreversePerm :
      (matchingIndicesThrough values (reverseSeamKey half) values.size).Perm
        ((List.range values.size).filter reverse) := by
    have hfilter :
        List.filter
            (fun i => seamKey values[i]! == reverseSeamKey half)
            (List.range values.size) =
          List.filter reverse (List.range values.size) := by
      apply List.filter_congr
      intro i hi
      simpa [reverse] using reverseSeamKey_beq_comm values[i]! half
    simpa [matchingIndicesThrough, hfilter] using
      List.reverse_perm
        ((List.range values.size).filter
          (fun i => seamKey values[i]! == reverseSeamKey half))
  have hraw :
      (seamIndices (seamBuckets halves) half).Perm
        ((List.range values.size).filter (fun i => forward i || reverse i)) := by
    by_cases hseam : half.b = half.c
    · simp only [seamIndices, hseam, beq_self_eq_true, if_true, hbucket]
      have hsame (i : Nat) : reverse i = forward i := by
        cases hhalf : half
        cases hother : values[i]!
        rw [hhalf] at hseam
        simp only [forward, reverse, seamKey, reverseSeamKey, hhalf, hother, hseam]
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        constructor <;> intro h
        · cases h
          rfl
        · cases h
          rfl
      refine List.Perm.trans hforwardPerm ?_
      apply List.Perm.of_eq
      apply List.filter_congr
      intro i hi
      simp [hsame i]
    · have hneq : (half.b == half.c) = false := by
        simpa [beq_iff_eq] using hseam
      have hdisjoint : ∀ i, forward i = true → reverse i = true → False := by
        intro i hf hr
        exact seamKey_filters_disjoint half values[i]! hseam
          (beq_iff_eq.mp hf) (beq_iff_eq.mp hr)
      have hparts :=
        filter_or_perm_append (List.range values.size) forward reverse hdisjoint
      simp only [seamIndices, hneq, if_false, hbucket]
      exact List.Perm.trans (List.Perm.append hforwardPerm hreversePerm)
        hparts.symm
  have hpred : ∀ i, sameSeam half values[i]! =
      (forward i || reverse i) := by
    intro i
    simpa [forward, reverse] using sameSeam_pred_eq_keys half values[i]!
  have hspec :
      partnerCandidates halves index =
        (List.range values.size).filter
          (fun i => keep i && (forward i || reverse i)) := by
    rw [partnerCandidates, hd]
    apply List.filter_congr
    intro i hi
    have hiv : i < values.size := by simpa [hd] using (List.mem_range.mp hi)
    rw [← hpred i]
    simp [half, keep, hvalues i hiv]
  rw [hspec]
  change (seamIndices (seamBuckets halves) half |>.filter keep).Perm
    ((List.range values.size).filter
      (fun i => keep i && (forward i || reverse i)))
  simpa [List.filter_filter] using hraw.filter keep

@[expose] def partnerIndexFast
    (halves : List Half) (buckets : Std.HashMap SeamKey (List Nat))
    (index : Nat) : Option Nat :=
  let candidates := partnerCandidatesFast halves buckets index
  match candidates with
  | [j] => some j
  | _ => none

/-- `partnerIndexFast` over an `Array`: array indexing is constant time, while
indexing a `List` walks it, which made the merge quadratic. -/
@[expose] def partnerIndexFastArr
    (values : Array Half) (buckets : Std.HashMap SeamKey (List Nat))
    (index : Nat) : Option Nat :=
  match (seamIndices buckets values[index]!).filter (fun other => other != index) with
  | [j] => some j
  | _ => none

theorem partnerIndexFastArr_eq (halves : List Half)
    (buckets : Std.HashMap SeamKey (List Nat)) (index : Nat) :
    partnerIndexFastArr halves.toArray buckets index =
      partnerIndexFast halves buckets index := by
  simp [partnerIndexFastArr, partnerIndexFast, partnerCandidatesFast]

@[expose] def mergeHalves (halves : List Half) : Array Tile :=
  let values := halves.toArray
  let buckets := seamBuckets halves
  mergeHalvesBy halves (partnerIndexFastArr values buckets)

/-- The array-indexed merge equals the list-indexed form used by the proofs. -/
theorem mergeHalves_eq_list (halves : List Half) :
    mergeHalves halves =
      mergeHalvesBy halves (partnerIndexFast halves (seamBuckets halves)) := by
  have h : partnerIndexFastArr halves.toArray (seamBuckets halves) =
      partnerIndexFast halves (seamBuckets halves) := by
    funext index
    exact partnerIndexFastArr_eq halves _ index
  show mergeHalvesBy halves (partnerIndexFastArr halves.toArray (seamBuckets halves)) = _
  rw [h]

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
theorem partnerIndexFast_eq_spec (halves : List Half) (index : Nat) :
    partnerIndexFast halves (seamBuckets halves) index =
      partnerIndex halves index := by
  change uniquePartner (partnerCandidatesFast halves (seamBuckets halves) index) =
    uniquePartner (partnerCandidates halves index)
  exact uniquePartner_of_perm (partnerCandidatesFast_perm_spec halves index)

theorem mergeHalves_fast_eq_spec (halves : List Half) :
    mergeHalves halves = mergeHalvesSpec halves := by
  rw [mergeHalves_eq_list]
  simp [mergeHalvesSpec]
  congr 1
  funext index
  exact partnerIndexFast_eq_spec halves index

theorem mergeHalvesBy_contains_pair
    (halves : List Half) (partner : Nat → Option Nat)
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
    result := result.push (if tile.kind then 1.0 else 0.0)
    result := result.push (Float.ofNat tile.vertices.size)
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

end TessellaExact.P2
