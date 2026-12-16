module

public import Tessella.Exact.Tilings.Penrose.P3
public import Tessella.Native.Tilings.Penrose.P3
public import Tessella.Proofs.Runtime.Penrose.P2Bounds
import Mathlib.Tactic.IntervalCases

/-!
# Coefficient bounds for the exact unit P3 wheel

Mirrors `Tessella.Proofs.Runtime.P2Bounds`: every unit-wheel P3 half retained by
Float-box pruning fits in signed 64-bit integers through depth 16, as do all
intermediate operations of `P2.lineMap` at depths below 16.
-/

public section

namespace Tessella.Exact.P3

@[expose] def HalfBound (bound : Int) (half : ExactHalf) : Prop :=
  P2.CoordinateBound bound half.a ∧ P2.CoordinateBound bound half.b ∧
    P2.CoordinateBound bound half.c

instance (bound : Int) (half : ExactHalf) : Decidable (HalfBound bound half) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem children_bound {bound : Int} {half : ExactHalf}
    (hbound : 0 ≤ bound) (h : HalfBound bound half) :
    ∀ child ∈ children half, HalfBound (7 * bound) child := by
  obtain ⟨ha, hb, hc⟩ := h
  have ha' := P2.coordinateBound_mono ha (by omega : bound ≤ 7 * bound)
  have hb' := P2.coordinateBound_mono hb (by omega : bound ≤ 7 * bound)
  have hc' := P2.coordinateBound_mono hc (by omega : bound ≤ 7 * bound)
  have hab := P2.lineMap_bound ha hb
  have hba := P2.lineMap_bound hb ha
  have hbc := P2.lineMap_bound hb hc
  cases hk : half.kind <;>
    simp [children, Half.children, hk, HalfBound, ha', hb', hc', hab, hba, hbc]

theorem rotatedWheel_bound (k : Nat) (hk : k ≤ 9) :
    ∀ half ∈ rotatedWheel k 1, HalfBound 1 half := by
  interval_cases k <;> decide

theorem generateHalvesRotated_bound (k depth : Nat) (hk : k ≤ 9) :
    ∀ half ∈ generateHalvesRotated k 1 depth,
      HalfBound ((7 : Int) ^ depth) half := by
  induction depth with
  | zero =>
      simpa [generateHalvesRotated, Half.iterateSubdivide] using rotatedWheel_bound k hk
  | succ depth ih =>
      intro half hhalf
      simp only [generateHalvesRotated, Half.iterateSubdivide, List.mem_flatMap] at hhalf
      obtain ⟨parent, hparent, hchild⟩ := hhalf
      have h := children_bound (by positivity) (ih parent hparent) half hchild
      simpa [pow_succ, mul_comm] using h

theorem generateHalvesPrunedRotated_bound (k depth : Nat) (hk : k ≤ 9)
    (box : Tessella.Native.FloatBox) :
    ∀ half ∈ Tessella.Native.P3.generateHalvesPrunedRotated k 1 depth box,
      HalfBound ((7 : Int) ^ depth) half := by
  intro half hhalf
  exact generateHalvesRotated_bound k depth hk half
    (Tessella.Native.P3.generateHalvesPrunedRotated_subset k 1 depth box half hhalf)

/-- Every retained P3 half has signed-64-bit coefficients through depth 16. -/
theorem native_p3_halves_int64_safe (k depth : Nat) (hk : k ≤ 9) (hd : depth ≤ 16)
    (box : Tessella.Native.FloatBox) :
    ∀ half ∈ Tessella.Native.P3.generateHalvesPrunedRotated k 1 depth box,
      HalfBound (2 ^ 63 - 1) half := by
  intro half hhalf
  obtain ⟨ha, hb, hc⟩ := generateHalvesPrunedRotated_bound k depth hk box half hhalf
  have hbound : (7 : Int) ^ depth ≤ 2 ^ 63 - 1 := by
    have h := P2.native_depth_bound depth hd
    norm_num at h ⊢
    omega
  exact ⟨P2.coordinateBound_mono ha hbound, P2.coordinateBound_mono hb hbound,
    P2.coordinateBound_mono hc hbound⟩

/-- Each interpolation in the next P3 subdivision has signed-64-bit intermediates. -/
theorem native_p3_subdivision_intermediates_safe (k depth : Nat)
    (hk : k ≤ 9) (hd : depth < 16) (box : Tessella.Native.FloatBox) :
    ∀ half ∈ Tessella.Native.P3.generateHalvesPrunedRotated k 1 depth box,
      P2.LineMapInt64Safe half.a half.b ∧ P2.LineMapInt64Safe half.b half.a ∧
        P2.LineMapInt64Safe half.b half.c := by
  intro half hhalf
  obtain ⟨ha, hb, hc⟩ := generateHalvesPrunedRotated_bound k depth hk box half hhalf
  have hmax : 7 * (7 : Int) ^ depth < 2 ^ 63 := by
    have h := P2.native_depth_bound (depth + 1) (by omega)
    rw [pow_succ] at h
    norm_num at h ⊢
    omega
  exact ⟨P2.lineMap_intermediates_safe ha hb hmax, P2.lineMap_intermediates_safe hb ha hmax,
    P2.lineMap_intermediates_safe hb hc hmax⟩

end Tessella.Exact.P3
