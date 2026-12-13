module

public import TessellaExact.FloatOf

/-!
# Exact E8 roots and nearest-neighbour graph

Coordinates are doubled: physical vectors are `r / 2`, so roots have integer
coordinates of squared norm 8. The enumerator uses the two parity classes of
the E8 lattice; no floating-point arithmetic is used to construct the graph.
-/

public section

namespace TessellaExact.E8

abbrev Root := List Int

@[expose] def sq (x : Int) : Nat := x.natAbs ^ 2

@[expose] def coordinateNormSq (r : Root) : Nat :=
  (r.map sq).sum

@[expose] def words (alphabet : List Int) : Nat → Nat → List Root
  | 0, energy => if energy = 0 then [[]] else []
  | n + 1, energy => alphabet.flatMap fun value =>
      if sq value ≤ energy then
        (words alphabet n (energy - sq value)).map (value :: ·)
      else []

/-- E8 shell roots have doubled coordinates all even or all odd, with sum
divisible by four. -/
@[expose] def LatticeCoordinates (r : Root) : Prop :=
  r.length = 8 ∧ r.sum % 4 = 0 ∧
    ((∀ value ∈ r, value % 2 = 0) ∨ ∀ value ∈ r, value % 2 = 1)

@[expose] def shell (alphabet : List Int) : List Root :=
  (words alphabet 8 8).filter fun r => r.sum % 4 == 0

/-- The first shell, in a deterministic order: integer roots, then half-integer
roots, with physical coordinates obtained by dividing these by two. -/
@[expose] def roots : List Root :=
  shell [-2, 0, 2] ++ shell [-1, 1]

theorem mem_words (alphabet : List Int) (r : Root) (n energy : Nat) :
    r ∈ words alphabet n energy ↔
      r.length = n ∧ (r.map sq).sum = energy ∧ ∀ value ∈ r, value ∈ alphabet := by
  induction n generalizing r energy with
  | zero =>
      cases r <;> cases energy <;> simp [words]
  | succ n ih =>
      cases r with
      | nil => simp [words]
      | cons head tail =>
          simp only [words, List.mem_flatMap]
          constructor
          · rintro ⟨value, hvalue, htail⟩
            split at htail
            · obtain ⟨rest, hrest, heq⟩ := List.mem_map.mp htail
              cases heq
              obtain ⟨hlen, hnorm, hvalues⟩ := (ih _ _).mp hrest
              simp_all
            · simp at htail
          · rintro ⟨hlen, hnorm, hvalues⟩
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            simp only [List.map_cons, List.sum_cons] at hnorm
            refine ⟨head, hvalues _ (by simp), ?_⟩
            rw [ite_eq_left (by omega)]
            apply List.mem_map.mpr
            refine ⟨tail, (ih _ _).mpr ⟨hlen, by omega, ?_⟩, rfl⟩
            exact fun value hvalue => hvalues value (List.mem_cons_of_mem _ hvalue)

private theorem entry_le_sum (values : List Nat) (value : Nat) (h : value ∈ values) :
    value ≤ values.sum := by
  induction values with
  | nil => contradiction
  | cons head tail ih =>
      simp only [List.mem_cons] at h
      rw [List.sum_cons]
      rcases h with rfl | h
      · omega
      · have := ih h
        omega

theorem coordinate_abs_le_two (r : Root) (h : coordinateNormSq r = 8)
    {value : Int} (hv : value ∈ r) : -2 ≤ value ∧ value ≤ 2 := by
  have hsq := entry_le_sum _ _ (List.mem_map_of_mem (f := sq) hv)
  have hnorm : (r.map sq).sum = 8 := by simpa [coordinateNormSq] using h
  rw [hnorm] at hsq
  have habs : value.natAbs ≤ 2 := by
    by_cases hlarge : 3 ≤ value.natAbs
    · have hpow := Nat.pow_le_pow_left hlarge 2
      change value.natAbs ^ 2 ≤ 8 at hsq
      omega
    · omega
  cases value <;> simp_all <;> omega

theorem root_iff (r : Root) :
    r ∈ roots ↔ LatticeCoordinates r ∧ coordinateNormSq r = 8 := by
  change r ∈ roots ↔
    (r.length = 8 ∧ r.sum % 4 = 0 ∧
      ((∀ value ∈ r, value % 2 = 0) ∨ ∀ value ∈ r, value % 2 = 1)) ∧
      (r.map sq).sum = 8
  simp only [roots, shell, List.mem_append, List.mem_filter, beq_iff_eq, mem_words]
  constructor
  · rintro (⟨⟨hlen, hnorm, hvalues⟩, hsum⟩ |
      ⟨⟨hlen, hnorm, hvalues⟩, hsum⟩)
    · refine ⟨⟨hlen, hsum, Or.inl ?_⟩, hnorm⟩
      intro value hv
      specialize hvalues value hv
      simp at hvalues
      omega
    · refine ⟨⟨hlen, hsum, Or.inr ?_⟩, hnorm⟩
      intro value hv
      specialize hvalues value hv
      simp at hvalues
      omega
  · rintro ⟨⟨hlen, hsum, heven | hodd⟩, hnorm⟩
    · left
      refine ⟨⟨hlen, hnorm, ?_⟩, hsum⟩
      intro value hv
      have hnorm' : coordinateNormSq r = 8 := by simpa [coordinateNormSq] using hnorm
      have hbound := coordinate_abs_le_two _ hnorm' hv
      specialize heven value hv
      simp
      omega
    · right
      refine ⟨⟨hlen, hnorm, ?_⟩, hsum⟩
      intro value hv
      have hnorm' : coordinateNormSq r = 8 := by simpa [coordinateNormSq] using hnorm
      have hbound := coordinate_abs_le_two _ hnorm' hv
      specialize hodd value hv
      simp
      omega

@[expose] def dot : Root → Root → Int
  | left :: lefts, right :: rights => left * right + dot lefts rights
  | _, _ => 0

@[expose] def doubledDistanceSq : Root → Root → Nat
  | left :: lefts, right :: rights =>
      (left - right).natAbs ^ 2 + doubledDistanceSq lefts rights
  | _, _ => 0

@[expose] def edgesFrom : List (Root × Nat) → List (Nat × Nat)
  | [] => []
  | (root, index) :: rest =>
      (rest.filterMap fun (other, otherIndex) =>
        if dot root other == 4 then some (index, otherIndex) else none) ++ edgesFrom rest

/-- Each unordered pair is examined exactly once, in increasing root-index order. -/
@[expose] def edges : List (Nat × Nat) :=
  edgesFrom roots.zipIdx

@[expose] def nearestCheck : List Root → Bool
  | [] => true
  | root :: rest =>
      rest.all (fun other =>
        let distance := doubledDistanceSq root other
        decide (8 ≤ distance ∧ (distance = 8 ↔ dot root other = 4))) &&
          nearestCheck rest

theorem doubledDistanceSq_comm (left right : Root) :
    doubledDistanceSq left right = doubledDistanceSq right left := by
  induction left generalizing right with
  | nil => cases right <;> rfl
  | cons head tail ih =>
      cases right with
      | nil => rfl
      | cons other rest =>
          simp only [doubledDistanceSq]
          rw [ih rest, ← Int.neg_sub head other, Int.natAbs_neg]

theorem dot_comm (left right : Root) : dot left right = dot right left := by
  induction left generalizing right with
  | nil => cases right <;> rfl
  | cons head tail ih =>
      cases right with
      | nil => rfl
      | cons other rest => simp [dot, ih, Int.mul_comm]

@[expose] def simpleRoots : List Root :=
  [[1, -1, -1, -1, -1, -1, -1, 1],
   [2, 2, 0, 0, 0, 0, 0, 0],
   [-2, 2, 0, 0, 0, 0, 0, 0],
   [0, -2, 2, 0, 0, 0, 0, 0],
   [0, 0, -2, 2, 0, 0, 0, 0],
   [0, 0, 0, -2, 2, 0, 0, 0],
   [0, 0, 0, 0, -2, 2, 0, 0],
   [0, 0, 0, 0, 0, -2, 2, 0]]

@[expose] def reflect (root simpleRoot : Root) : Root :=
  List.zipWith (fun x a => x - (dot root simpleRoot / 4) * a) root simpleRoot

/-- The Coxeter element applies simple reflections in the displayed order. -/
@[expose] def coxeter (root : Root) : Root :=
  simpleRoots.foldl (fun current simpleRoot => reflect current simpleRoot) root

@[expose] def iterateCoxeter (root : Root) : Nat → Root
  | 0 => root
  | n + 1 => coxeter (iterateCoxeter root n)

@[expose] def coxeterOrbit : List Root :=
  (List.range 30).map (iterateCoxeter simpleRoots.head!)

@[expose] def coxeterOrbitIndices : List Nat :=
  coxeterOrbit.map fun root => roots.idxOf root

/-- Versioned graph ABI: `[version, roots, edges, doubled coordinates,
ordered edge endpoints, Coxeter orbit root IDs]`. -/
@[expose] def graphPayload : FloatArray := Id.run do
  let mut output := FloatArray.emptyWithCapacity 15393
  output := output.push (floatOfNat 1)
  output := output.push (floatOfNat roots.length)
  output := output.push (floatOfNat edges.length)
  for root in roots do
    for coordinate in root do
      output := output.push (floatOfInt coordinate)
  for edge in edges do
    output := output.push (floatOfNat edge.1)
    output := output.push (floatOfNat edge.2)
  for index in coxeterOrbitIndices do
    output := output.push (floatOfNat index)
  return output

end TessellaExact.E8
