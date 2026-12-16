module

public import Tessella.Exact.Algebra.Icosian
public import Tessella.Exact.Tilings.Periodic.Cover

/-!
# Exact 4D icosian acceptance window

The internal coordinates and the 600-cell facet normals are both Galois
conjugated. Quaternion coordinates are doubled, so the exact facet margin
is four times the geometric margin. The window uses strict inequalities.
-/

public section

namespace Tessella.Exact.ElserSloane

@[expose] def galois (p : Phi4) : Phi4 :=
  ⟨ZPhi.conj p.c0, ZPhi.conj p.c1, ZPhi.conj p.c2, ZPhi.conj p.c3⟩

@[expose] def swapLast (p : Phi4) : Phi4 := ⟨p.c0, p.c1, p.c3, p.c2⟩

/-- Convert {lit}`a + b*phi` to twice its value in {lit}`Z[sqrt 5]`. -/
@[expose] def twiceAsQuadratic (x : ZPhi) : QuadraticInt 5 :=
  ⟨2*x.a + x.b, x.b⟩

@[expose] def isPositive (x : ZPhi) : Bool := (twiceAsQuadratic x).isPos

/-- Four times the margin between a 120-cell facet and an internal point. -/
@[expose] def margin (radius : ZPhi) (x : Icosian) (normal : Phi4) : ZPhi :=
  ZPhi.sub (ZPhi.mul (ZPhi.ofInt 4) radius)
    (Phi4.dot (galois (Icosian.numerator x)) (galois normal))

/-- Strict acceptance for a window with the supplied exact inradius. -/
@[expose] def accepted (radius : ZPhi) (x : Icosian) : Bool :=
  Icosian.unitNumerators.all fun normal ↦ isPositive (margin radius x normal)

@[expose] def inflate : Nat → Icosian → Icosian
  | 0, x => x
  | n + 1, x => Icosian.scale ZPhi.phi (inflate n x)

@[expose] def coordinateList (p : Phi4) : List ZPhi := [p.c0, p.c1, p.c2, p.c3]

/-- The open physical cube {lit}`(-bound, bound)^4`, tested without dividing coordinates. -/
@[expose] def inPhysicalBox (bound : Nat) (x : Icosian) : Bool :=
  (coordinateList (Icosian.numerator x)).all fun z ↦
    isPositive (ZPhi.ofInt (2 * bound) - z) &&
      isPositive (ZPhi.ofInt (2 * bound) + z)

@[expose] def queryBound (radius : ZPhi) (bound : Nat) : Nat :=
  100 * (bound + radius.a.natAbs + 2 * radius.b.natAbs + 1)

@[expose] def integerCandidates (bound : Nat) : List Int :=
  (List.range (2 * bound + 1)).map fun (i : Nat) ↦ (i : Int) - bound

@[expose] def scalarCandidates (bound : Nat) : List ZPhi :=
  (integerCandidates bound).flatMap fun a ↦
    (integerCandidates bound).map fun b ↦ ⟨a, b⟩

@[expose] def basisCandidates (bound : Nat) : List Icosian :=
  (scalarCandidates bound).flatMap fun a ↦
    (scalarCandidates bound).flatMap fun b ↦
      (scalarCandidates bound).flatMap fun c ↦
        (scalarCandidates bound).map fun d ↦ ⟨⟨a, b, c, d⟩⟩

/-- Finite basis search with a derived bound for the physical query and internal window. -/
@[expose] def generateBox (radius : ZPhi) (bound : Nat) : List Icosian :=
  if bound = 0 then [] else
    (basisCandidates (queryBound radius bound)).filter fun x ↦
      accepted radius x && inPhysicalBox bound x

structure QueryLimit where
  candidates : Nat
  limit : Nat
  deriving DecidableEq, Repr

@[expose] def candidateCount (radius : ZPhi) (bound : Nat) : Nat :=
  if bound = 0 then 0 else (2 * queryBound radius bound + 1) ^ 8

/-- Reject an oversized search before constructing any candidate list. -/
@[expose] def generateBoxChecked (radius : ZPhi) (bound limit : Nat) :
    Except QueryLimit (List Icosian) :=
  if candidateCount radius bound ≤ limit then .ok (generateBox radius bound)
  else .error ⟨candidateCount radius bound, limit⟩

theorem generateBoxChecked_ok (radius : ZPhi) (bound limit : Nat)
    (h : candidateCount radius bound ≤ limit) :
    generateBoxChecked radius bound limit = .ok (generateBox radius bound) := by
  simp only [generateBoxChecked, ite_eq_left h]

theorem generateBoxChecked_rejects (radius : ZPhi) (bound limit : Nat)
    (h : limit < candidateCount radius bound) :
    generateBoxChecked radius bound limit = .error ⟨candidateCount radius bound, limit⟩ := by
  simp only [generateBoxChecked, ite_eq_right (Nat.not_le.mpr h)]

theorem scalarCandidates_length (bound : Nat) :
    (scalarCandidates bound).length = (2 * bound + 1) ^ 2 := by
  simp [scalarCandidates, integerCandidates, List.length_flatMap, Function.comp_def,
    List.map_const', List.sum_replicate_nat, Nat.pow_succ]

theorem basisCandidates_length (bound : Nat) :
    (basisCandidates bound).length = (2 * bound + 1) ^ 8 := by
  simp [basisCandidates, List.length_flatMap, scalarCandidates_length, List.map_const',
    List.sum_replicate_nat, Nat.pow_succ, Nat.mul_assoc]

theorem generateBox_count_le (radius : ZPhi) (bound : Nat) :
    (generateBox radius bound).length ≤ candidateCount radius bound := by
  by_cases h : bound = 0
  · simp only [generateBox, candidateCount, ite_eq_left h, List.length_nil, Nat.le_refl]
  · simp only [generateBox, candidateCount, ite_eq_right h]
    rw [← basisCandidates_length]
    exact List.length_filter_le _ _

theorem mem_integerCandidates_iff (bound : Nat) (z : Int) :
    z ∈ integerCandidates bound ↔ -(bound : Int) ≤ z ∧ z ≤ bound := by
  simp only [integerCandidates, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro hz
    refine ⟨(z + bound).toNat, ?_, ?_⟩ <;> omega

theorem mem_scalarCandidates_iff (bound : Nat) (z : ZPhi) :
    z ∈ scalarCandidates bound ↔
      (-(bound : Int) ≤ z.a ∧ z.a ≤ bound) ∧ (-(bound : Int) ≤ z.b ∧ z.b ≤ bound) := by
  simp only [scalarCandidates, List.mem_flatMap, List.mem_map, mem_integerCandidates_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨ha, hb⟩
  · intro hz
    exact ⟨z.a, hz.1, z.b, hz.2, by cases z; rfl⟩

theorem mem_basisCandidates_iff (bound : Nat) (x : Icosian) :
    x ∈ basisCandidates bound ↔
      x.coeff.c0 ∈ scalarCandidates bound ∧ x.coeff.c1 ∈ scalarCandidates bound ∧
        x.coeff.c2 ∈ scalarCandidates bound ∧ x.coeff.c3 ∈ scalarCandidates bound := by
  simp only [basisCandidates, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
    exact ⟨ha, hb, hc, hd⟩
  · intro hx
    exact ⟨x.coeff.c0, hx.1, x.coeff.c1, hx.2.1, x.coeff.c2, hx.2.2.1,
      x.coeff.c3, hx.2.2.2, by cases x; cases ‹Phi4›; rfl⟩

theorem generateBox_sound (radius : ZPhi) (bound : Nat) (x : Icosian)
    (hx : x ∈ generateBox radius bound) :
    accepted radius x = true ∧ inPhysicalBox bound x = true := by
  by_cases h : bound = 0
  · simp only [generateBox, ite_eq_left h, List.not_mem_nil] at hx
  · have hh := List.mem_filter.mp (show x ∈
        (basisCandidates (queryBound radius bound)).filter
          (fun x ↦ accepted radius x && inPhysicalBox bound x) by
      simpa only [generateBox, ite_eq_right h] using hx)
    simpa only [Bool.and_eq_true] using hh.2

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

private theorem normals_neg_check :
    (Icosian.unitNumerators.all fun n ↦ Icosian.unitNumerators.contains (Phi4.neg n)) = true := by
  decide +kernel

/-- Galois conjugation of the normal set is an orthogonal coordinate swap. -/
theorem conjugate_normals_are_swapped :
    ((Icosian.unitNumerators.map galois).all fun p ↦
      (Icosian.unitNumerators.map swapLast).contains p) = true ∧
    ((Icosian.unitNumerators.map swapLast).all fun p ↦
      (Icosian.unitNumerators.map galois).contains p) = true := by
  decide +kernel

theorem normal_neg_closed (n : Phi4) (hn : n ∈ Icosian.unitNumerators) :
    Phi4.neg n ∈ Icosian.unitNumerators := by
  have h := List.all_eq_true.mp normals_neg_check n hn
  simpa only [List.contains_iff_mem] using h

end Tessella.Exact.ElserSloane
