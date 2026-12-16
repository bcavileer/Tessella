module

public import Tessella.Native.Entry
public import Tessella.Native.Tilings.Penrose.P3
public import Tessella.Proofs.Runtime.Penrose.P3Bounds
public import Tessella.Proofs.Runtime.Penrose.P2
import Init.Data.Range.Lemmas

/-!
# Correspondence for the native P3 entry point

Mirrors `Tessella.Proofs.Runtime.P2`: connects the actual {name}`forIn` loop of
{lit}`penroseP3Floats` (including early exit on {lit}`maxP2Halves`) to the recursive
pruned P3 generator and composes directly with `Tessella.Proofs.Runtime.P3Bounds`.
-/

public section

open Tessella.Exact

namespace Tessella.Native

private theorem p3_loop_list_success (xs : List Nat) (k i : Nat) (box : FloatBox)
    (result : Option FloatArray)
    (h : ∀ j, i < j → j ≤ i + xs.length →
      (Tessella.Native.P3.generateHalvesPrunedRotated k 1 j box).length ≤ maxP2Halves) :
    (forIn xs (none, Tessella.Native.P3.generateHalvesPrunedRotated k 1 i box)
      (fun _ s =>
        let halves := Tessella.Native.P3.subdividePruned s.2 box
        if maxP2Halves < halves.length then
          pure (ForInStep.done (some result, halves))
        else pure (ForInStep.yield (none, halves))) : Id (Option (Option FloatArray) × List P3.ExactHalf)) =
      (none, Tessella.Native.P3.generateHalvesPrunedRotated k 1 (i + xs.length) box) := by
  induction xs generalizing i with
  | nil => simp only [List.length_nil, Nat.add_zero, List.forIn_nil]; rfl
  | cons x xs ih =>
      simp only [List.length_cons] at h
      have hnext := h (i + 1) (by omega) (by simp)
      simp only [List.forIn_cons, List.length_cons]
      split
      · rename_i hbad
        simp only [Tessella.Native.P3.generateHalvesPrunedRotated] at hnext
        omega
      · change (forIn xs (none, Tessella.Native.P3.generateHalvesPrunedRotated k 1 (i + 1) box)
          (fun _ s =>
            let halves := Tessella.Native.P3.subdividePruned s.2 box
            if maxP2Halves < halves.length then
              pure (ForInStep.done (some result, halves))
            else pure (ForInStep.yield (none, halves))) :
              Id (Option (Option FloatArray) × List P3.ExactHalf)) = _
        have heq : i + (xs.length + 1) = i + 1 + xs.length := by omega
        rw [heq]
        apply ih (i + 1)
        intro j hj hjmax
        apply h j <;> omega

private theorem p3_loop_list_failure (xs : List Nat) (k i j : Nat) (box : FloatBox)
    (result : Option FloatArray) (hij : i < j) (hj : j ≤ i + xs.length)
    (hprev : ∀ t, i < t → t < j →
      (Tessella.Native.P3.generateHalvesPrunedRotated k 1 t box).length ≤ maxP2Halves)
    (hbad : maxP2Halves < (Tessella.Native.P3.generateHalvesPrunedRotated k 1 j box).length) :
    (forIn xs (none, Tessella.Native.P3.generateHalvesPrunedRotated k 1 i box)
      (fun _ s =>
        let halves := Tessella.Native.P3.subdividePruned s.2 box
        if maxP2Halves < halves.length then
          pure (ForInStep.done (some result, halves))
        else pure (ForInStep.yield (none, halves))) : Id (Option (Option FloatArray) × List P3.ExactHalf)) =
      (some result, Tessella.Native.P3.generateHalvesPrunedRotated k 1 j box) := by
  induction xs generalizing i with
  | nil => simp at hj; omega
  | cons x xs ih =>
      simp only [List.length_cons] at hj
      simp only [List.forIn_cons]
      split
      · rename_i hfirst
        have heq : i + 1 = j := by
          cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hij) with
          | inl hlt =>
              have hgood := hprev (i + 1) (by omega) hlt
              simp only [Tessella.Native.P3.generateHalvesPrunedRotated] at hgood
              omega
          | inr heq => exact heq
        subst j
        rfl
      · rename_i hfirst
        have hne : i + 1 < j := by
          have : i + 1 ≠ j := by
            intro heq
            subst j
            simp only [Tessella.Native.P3.generateHalvesPrunedRotated] at hbad
            omega
          omega
        change (forIn xs (none, Tessella.Native.P3.generateHalvesPrunedRotated k 1 (i + 1) box)
          (fun _ s =>
            let halves := Tessella.Native.P3.subdividePruned s.2 box
            if maxP2Halves < halves.length then
              pure (ForInStep.done (some result, halves))
            else pure (ForInStep.yield (none, halves))) :
              Id (Option (Option FloatArray) × List P3.ExactHalf)) = _
        apply ih (i + 1) hne (by omega) ?_
        intro t ht htj
        apply hprev t <;> omega

theorem p3_loop_success (k depth : Nat) (box : FloatBox)
    (result : Option FloatArray)
    (h : ∀ j, 0 < j → j ≤ depth →
      (Tessella.Native.P3.generateHalvesPrunedRotated k 1 j box).length ≤ maxP2Halves) :
    (forIn [0:depth] (none, P3.rotatedWheel k 1)
      (fun _ s =>
        let halves := Tessella.Native.P3.subdividePruned s.2 box
        if maxP2Halves < halves.length then
          pure (ForInStep.done (some result, halves))
        else pure (ForInStep.yield (none, halves))) : Id (Option (Option FloatArray) × List P3.ExactHalf)) =
      (none, Tessella.Native.P3.generateHalvesPrunedRotated k 1 depth box) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size, Tessella.Native.P3.generateHalvesPrunedRotated] using
    p3_loop_list_success (List.range' 0 depth 1) k 0 box result (by simpa using h)

theorem p3_loop_limit (k depth j : Nat) (box : FloatBox)
    (result : Option FloatArray) (hj0 : 0 < j) (hj : j ≤ depth)
    (hprev : ∀ t, 0 < t → t < j →
      (Tessella.Native.P3.generateHalvesPrunedRotated k 1 t box).length ≤ maxP2Halves)
    (hbad : maxP2Halves < (Tessella.Native.P3.generateHalvesPrunedRotated k 1 j box).length) :
    (forIn [0:depth] (none, P3.rotatedWheel k 1)
      (fun _ s =>
        let halves := Tessella.Native.P3.subdividePruned s.2 box
        if maxP2Halves < halves.length then
          pure (ForInStep.done (some result, halves))
        else pure (ForInStep.yield (none, halves))) : Id (Option (Option FloatArray) × List P3.ExactHalf)) =
      (some result, Tessella.Native.P3.generateHalvesPrunedRotated k 1 j box) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size, Tessella.Native.P3.generateHalvesPrunedRotated] using
    p3_loop_list_failure (List.range' 0 depth 1) k 0 j box result hj0
      (by simpa using hj) hprev hbad

/-- A valid P3 request below the size limit renders the recursive pruned halves. -/
theorem penroseP3Floats_eq_renderPruned
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float)
    (hvalid : (!allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY) = false)
    (h : ∀ j, 0 < j → j ≤ depth.toNat →
      (Tessella.Native.P3.generateHalvesPrunedRotated rotationSteps.toNat 1 j
        ⟨minX, minY, maxX, maxY⟩).length ≤ maxP2Halves) :
    penroseP3Floats scale rotationSteps depth minX minY maxX maxY =
      renderP3Halves scale (Tessella.Native.P3.generateHalvesPrunedRotated
        rotationSteps.toNat 1 depth.toNat ⟨minX, minY, maxX, maxY⟩) := by
  unfold penroseP3Floats penroseP3Checked
  simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
  rw [p3_loop_success _ _ _ _ h]
  rfl

/-- A valid P3 request within the size limit renders the recursive pruned halves. -/
theorem penroseP3Checked_eq_renderPruned
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float)
    (hvalid : (!allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY) = false)
    (h : ∀ j, 0 < j → j ≤ depth.toNat →
      (Tessella.Native.P3.generateHalvesPrunedRotated rotationSteps.toNat 1 j
        ⟨minX, minY, maxX, maxY⟩).length ≤ maxP2Halves) :
    penroseP3Checked scale rotationSteps depth minX minY maxX maxY =
      some (renderP3Halves scale (Tessella.Native.P3.generateHalvesPrunedRotated
        rotationSteps.toNat 1 depth.toNat ⟨minX, minY, maxX, maxY⟩)) := by
  unfold penroseP3Checked
  simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
  rw [p3_loop_success _ _ _ none h]
  rfl

/-- Composes {name}`penroseP3Floats_eq_renderPruned` with the signed-64-bit P3
coefficient and {lit}`lineMap` intermediate guarantees through depth 16. -/
theorem penroseP3Floats_eq_renderPruned_int64_safe
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float)
    (hvalid : (!allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY) = false)
    (hdep : depth.toNat ≤ 16)
    (h : ∀ j, 0 < j → j ≤ depth.toNat →
      (Tessella.Native.P3.generateHalvesPrunedRotated rotationSteps.toNat 1 j
        ⟨minX, minY, maxX, maxY⟩).length ≤ maxP2Halves) :
    let box : FloatBox := ⟨minX, minY, maxX, maxY⟩
    let halves := Tessella.Native.P3.generateHalvesPrunedRotated rotationSteps.toNat 1 depth.toNat box
    penroseP3Floats scale rotationSteps depth minX minY maxX maxY =
      renderP3Halves scale halves ∧
    (∀ half ∈ halves, P3.HalfBound (2 ^ 63 - 1) half) ∧
    (∀ level, level < depth.toNat →
      ∀ half ∈ Tessella.Native.P3.generateHalvesPrunedRotated rotationSteps.toNat 1 level box,
        P2.LineMapInt64Safe half.a half.b ∧ P2.LineMapInt64Safe half.b half.a ∧
          P2.LineMapInt64Safe half.b half.c) := by
  obtain ⟨hrot, _⟩ :=
    penroseP2Floats_valid_bounds scale rotationSteps depth minX minY maxX maxY hvalid
  refine ⟨penroseP3Floats_eq_renderPruned scale rotationSteps depth minX minY maxX maxY hvalid h,
    P3.native_p3_halves_int64_safe rotationSteps.toNat depth.toNat hrot hdep _, ?_⟩
  intro level hlevel
  exact P3.native_p3_subdivision_intermediates_safe rotationSteps.toNat level hrot
    (by omega) _

private theorem exists_first_exceed_p3 (P : Nat → Prop) [DecidablePred P]
    {j : Nat} (hj0 : 0 < j) (hP : P j) :
    ∃ j₀, 0 < j₀ ∧ j₀ ≤ j ∧ (∀ t, 0 < t → t < j₀ → ¬ P t) ∧ P j₀ := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
      by_cases hprev : ∃ t, 0 < t ∧ t < j ∧ P t
      · obtain ⟨t, ht0, htj, hPt⟩ := hprev
        obtain ⟨j₀, hj₀0, hj₀t, hmin, hPj₀⟩ := ih t htj ht0 hPt
        exact ⟨j₀, hj₀0, Nat.le_trans hj₀t (Nat.le_of_lt htj), hmin, hPj₀⟩
      · refine ⟨j, hj0, Nat.le_refl j, ?_, hP⟩
        intro t ht0 htj hPt
        exact hprev ⟨t, ht0, htj, hPt⟩

/-- A valid P3 request returns empty if any subdivision level exceeds the limit. -/
theorem penroseP3Floats_eq_empty_of_limit
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float)
    (hvalid : (!allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY) = false)
    (hex : ∃ j, 0 < j ∧ j ≤ depth.toNat ∧
      maxP2Halves <
        (Tessella.Native.P3.generateHalvesPrunedRotated rotationSteps.toNat 1 j
          ⟨minX, minY, maxX, maxY⟩).length) :
    penroseP3Floats scale rotationSteps depth minX minY maxX maxY =
      FloatArray.emptyWithCapacity 0 := by
  obtain ⟨j, hj0, hj, hbad⟩ := hex
  obtain ⟨j₀, hj₀0, hj₀le, hmin, hbad₀⟩ :=
    exists_first_exceed_p3
      (fun t => maxP2Halves <
        (Tessella.Native.P3.generateHalvesPrunedRotated rotationSteps.toNat 1 t
          ⟨minX, minY, maxX, maxY⟩).length)
      hj0 hbad
  unfold penroseP3Floats penroseP3Checked
  simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
  rw [p3_loop_limit _ _ j₀ _ _ hj₀0 (Nat.le_trans hj₀le hj)
    (fun t ht htj => by have := hmin t ht htj; omega) hbad₀]
  rfl

/-- The checked P3 export rejects a request exceeding the half-count limit. -/
theorem penroseP3Checked_eq_none_of_limit
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float)
    (hvalid : (!allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY) = false)
    (hex : ∃ j, 0 < j ∧ j ≤ depth.toNat ∧
      maxP2Halves <
        (Tessella.Native.P3.generateHalvesPrunedRotated rotationSteps.toNat 1 j
          ⟨minX, minY, maxX, maxY⟩).length) :
    penroseP3Checked scale rotationSteps depth minX minY maxX maxY = none := by
  obtain ⟨j, hj0, hj, hbad⟩ := hex
  obtain ⟨j₀, hj₀0, hj₀le, hmin, hbad₀⟩ :=
    exists_first_exceed_p3
      (fun t => maxP2Halves <
        (Tessella.Native.P3.generateHalvesPrunedRotated rotationSteps.toNat 1 t
          ⟨minX, minY, maxX, maxY⟩).length)
      hj0 hbad
  unfold penroseP3Checked
  simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
  rw [p3_loop_limit _ _ j₀ _ none hj₀0 (Nat.le_trans hj₀le hj)
    (fun t ht htj => by have := hmin t ht htj; omega) hbad₀]
  rfl

end Tessella.Native
