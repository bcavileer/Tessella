module

public import Tessella.Native.Entry
public import Tessella.Native.Tilings.Penrose.P2
public import Tessella.Proofs.Runtime.Penrose.P2Bounds
import Init.Data.Range.Lemmas

/-!
# Correspondence for the native P2 entry point

The loop theorems describe the actual {name}`forIn` expression elaborated from the
entry point, including its early return. Because {lit}`rotationSteps` and {lit}`depth`
arrive as typed {name}`UInt32` values, the validation guard directly implies the
numeric bounds needed by `Tessella.Proofs.Runtime.P2Bounds`.
-/

public section

open Tessella.Exact

namespace Tessella.Native

private theorem loop_list_success (xs : List Nat) (k i : Nat) (box : FloatBox)
    (result : Option FloatArray)
    (h : ∀ j, i < j → j ≤ i + xs.length →
      (Tessella.Native.P2.generateHalvesPrunedRotated k 1 j box).length ≤ maxP2Halves) :
    (forIn xs (none, Tessella.Native.P2.generateHalvesPrunedRotated k 1 i box)
      (fun _ s =>
        let halves := Tessella.Native.P2.subdividePruned s.2 box
        if maxP2Halves < halves.length then
          pure (ForInStep.done (some result, halves))
        else pure (ForInStep.yield (none, halves))) : Id (Option (Option FloatArray) × List P2.ExactHalf)) =
      (none, Tessella.Native.P2.generateHalvesPrunedRotated k 1 (i + xs.length) box) := by
  induction xs generalizing i with
  | nil => simp only [List.length_nil, Nat.add_zero, List.forIn_nil]; rfl
  | cons x xs ih =>
      simp only [List.length_cons] at h
      have hnext := h (i + 1) (by omega) (by simp)
      simp only [List.forIn_cons, List.length_cons]
      split
      · rename_i hbad
        simp only [Tessella.Native.P2.generateHalvesPrunedRotated] at hnext
        omega
      · change (forIn xs (none, Tessella.Native.P2.generateHalvesPrunedRotated k 1 (i + 1) box)
          (fun _ s =>
            let halves := Tessella.Native.P2.subdividePruned s.2 box
            if maxP2Halves < halves.length then
              pure (ForInStep.done (some result, halves))
            else pure (ForInStep.yield (none, halves))) :
              Id (Option (Option FloatArray) × List P2.ExactHalf)) = _
        have heq : i + (xs.length + 1) = i + 1 + xs.length := by omega
        rw [heq]
        apply ih (i + 1)
        intro j hj hjmax
        apply h j <;> omega

private theorem loop_list_failure (xs : List Nat) (k i j : Nat) (box : FloatBox)
    (result : Option FloatArray) (hij : i < j) (hj : j ≤ i + xs.length)
    (hprev : ∀ t, i < t → t < j →
      (Tessella.Native.P2.generateHalvesPrunedRotated k 1 t box).length ≤ maxP2Halves)
    (hbad : maxP2Halves < (Tessella.Native.P2.generateHalvesPrunedRotated k 1 j box).length) :
    (forIn xs (none, Tessella.Native.P2.generateHalvesPrunedRotated k 1 i box)
      (fun _ s =>
        let halves := Tessella.Native.P2.subdividePruned s.2 box
        if maxP2Halves < halves.length then
          pure (ForInStep.done (some result, halves))
        else pure (ForInStep.yield (none, halves))) : Id (Option (Option FloatArray) × List P2.ExactHalf)) =
      (some result, Tessella.Native.P2.generateHalvesPrunedRotated k 1 j box) := by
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
              simp only [Tessella.Native.P2.generateHalvesPrunedRotated] at hgood
              omega
          | inr heq => exact heq
        subst j
        rfl
      · rename_i hfirst
        have hne : i + 1 < j := by
          have : i + 1 ≠ j := by
            intro heq
            subst j
            simp only [Tessella.Native.P2.generateHalvesPrunedRotated] at hbad
            omega
          omega
        change (forIn xs (none, Tessella.Native.P2.generateHalvesPrunedRotated k 1 (i + 1) box)
          (fun _ s =>
            let halves := Tessella.Native.P2.subdividePruned s.2 box
            if maxP2Halves < halves.length then
              pure (ForInStep.done (some result, halves))
            else pure (ForInStep.yield (none, halves))) :
              Id (Option (Option FloatArray) × List P2.ExactHalf)) = _
        apply ih (i + 1) hne (by omega) ?_
        intro t ht htj
        apply hprev t <;> omega

/-- Without a limit violation, the native loop returns the recursive halves. -/
theorem p2_loop_success (k depth : Nat) (box : FloatBox)
    (result : Option FloatArray)
    (h : ∀ j, 0 < j → j ≤ depth →
      (Tessella.Native.P2.generateHalvesPrunedRotated k 1 j box).length ≤ maxP2Halves) :
    (forIn [0:depth] (none, P2.rotatedWheel k 1)
      (fun _ s =>
        let halves := Tessella.Native.P2.subdividePruned s.2 box
        if maxP2Halves < halves.length then
          pure (ForInStep.done (some result, halves))
        else pure (ForInStep.yield (none, halves))) : Id (Option (Option FloatArray) × List P2.ExactHalf)) =
      (none, Tessella.Native.P2.generateHalvesPrunedRotated k 1 depth box) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size, Tessella.Native.P2.generateHalvesPrunedRotated] using
    loop_list_success (List.range' 0 depth 1) k 0 box result (by simpa using h)

/-- The native loop stops at the first level whose half count exceeds the limit. -/
theorem p2_loop_limit (k depth j : Nat) (box : FloatBox)
    (result : Option FloatArray) (hj0 : 0 < j) (hj : j ≤ depth)
    (hprev : ∀ t, 0 < t → t < j →
      (Tessella.Native.P2.generateHalvesPrunedRotated k 1 t box).length ≤ maxP2Halves)
    (hbad : maxP2Halves < (Tessella.Native.P2.generateHalvesPrunedRotated k 1 j box).length) :
    (forIn [0:depth] (none, P2.rotatedWheel k 1)
      (fun _ s =>
        let halves := Tessella.Native.P2.subdividePruned s.2 box
        if maxP2Halves < halves.length then
          pure (ForInStep.done (some result, halves))
        else pure (ForInStep.yield (none, halves))) : Id (Option (Option FloatArray) × List P2.ExactHalf)) =
      (some result, Tessella.Native.P2.generateHalvesPrunedRotated k 1 j box) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size, Tessella.Native.P2.generateHalvesPrunedRotated] using
    loop_list_failure (List.range' 0 depth 1) k 0 j box result hj0
      (by simpa using hj) hprev hbad

/-- Passing the native P2 guard guarantees {lean}`rotationSteps ≤ 9` and {lean}`depth ≤ 48`. -/
theorem penroseP2Floats_valid_bounds
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float)
    (hvalid : (!allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY) = false) :
    rotationSteps.toNat ≤ 9 ∧ depth.toNat ≤ 48 := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt,
    maxP2Depth, maxP2RotationSteps] at hvalid
  have h48 : (48 : UInt32).toNat = 48 := by decide
  have h9 : (9 : UInt32).toNat = 9 := by decide
  omega

/-- A valid request below the size limit renders the recursive pruned halves. -/
theorem penroseP2Floats_eq_renderPruned
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float)
    (hvalid : (!allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY) = false)
    (h : ∀ j, 0 < j → j ≤ depth.toNat →
      (Tessella.Native.P2.generateHalvesPrunedRotated rotationSteps.toNat 1 j
        ⟨minX, minY, maxX, maxY⟩).length ≤ maxP2Halves) :
    penroseP2Floats scale rotationSteps depth minX minY maxX maxY =
      renderP2Halves scale (Tessella.Native.P2.generateHalvesPrunedRotated
        rotationSteps.toNat 1 depth.toNat ⟨minX, minY, maxX, maxY⟩) := by
  unfold penroseP2Floats penroseP2Checked
  simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
  rw [p2_loop_success _ _ _ _ h]
  rfl

/-- A valid P2 request within the size limit renders the recursive pruned halves. -/
theorem penroseP2Checked_eq_renderPruned
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float)
    (hvalid : (!allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY) = false)
    (h : ∀ j, 0 < j → j ≤ depth.toNat →
      (Tessella.Native.P2.generateHalvesPrunedRotated rotationSteps.toNat 1 j
        ⟨minX, minY, maxX, maxY⟩).length ≤ maxP2Halves) :
    penroseP2Checked scale rotationSteps depth minX minY maxX maxY =
      some (renderP2Halves scale (Tessella.Native.P2.generateHalvesPrunedRotated
        rotationSteps.toNat 1 depth.toNat ⟨minX, minY, maxX, maxY⟩)) := by
  unfold penroseP2Checked
  simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
  rw [p2_loop_success _ _ _ none h]
  rfl

/-- A valid request through depth 16 below the size limit renders the recursive pruned halves,
whose coefficients fit in signed 64-bit integers and whose intermediate
{lit}`lineMap` subdivisions stay in signed 64-bit range at every level. -/
theorem penroseP2Floats_eq_renderPruned_int64_safe
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float)
    (hvalid : (!allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY) = false)
    (hdep : depth.toNat ≤ 16)
    (h : ∀ j, 0 < j → j ≤ depth.toNat →
      (Tessella.Native.P2.generateHalvesPrunedRotated rotationSteps.toNat 1 j
        ⟨minX, minY, maxX, maxY⟩).length ≤ maxP2Halves) :
    let box : FloatBox := ⟨minX, minY, maxX, maxY⟩
    let halves := Tessella.Native.P2.generateHalvesPrunedRotated rotationSteps.toNat 1 depth.toNat box
    penroseP2Floats scale rotationSteps depth minX minY maxX maxY =
      renderP2Halves scale halves ∧
    (∀ half ∈ halves, P2.HalfBound (2 ^ 63 - 1) half) ∧
    (∀ level, level < depth.toNat →
      ∀ half ∈ Tessella.Native.P2.generateHalvesPrunedRotated rotationSteps.toNat 1 level box,
        P2.LineMapInt64Safe half.a half.b ∧ P2.LineMapInt64Safe half.b half.c ∧
          P2.LineMapInt64Safe half.c half.a) := by
  obtain ⟨hrot, _⟩ :=
    penroseP2Floats_valid_bounds scale rotationSteps depth minX minY maxX maxY hvalid
  refine ⟨penroseP2Floats_eq_renderPruned scale rotationSteps depth minX minY maxX maxY hvalid h,
    P2.native_halves_int64_safe rotationSteps.toNat depth.toNat hrot hdep _, ?_⟩
  intro level hlevel
  exact P2.native_subdivision_intermediates_safe rotationSteps.toNat level hrot
    (by omega) _

private theorem penroseP2Floats_eq_empty_first_limit
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float)
    (hvalid : (!allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY) = false)
    (j : Nat) (hj0 : 0 < j) (hj : j ≤ depth.toNat)
    (hprev : ∀ t, 0 < t → t < j →
      (Tessella.Native.P2.generateHalvesPrunedRotated rotationSteps.toNat 1 t
        ⟨minX, minY, maxX, maxY⟩).length ≤ maxP2Halves)
    (hbad : maxP2Halves <
      (Tessella.Native.P2.generateHalvesPrunedRotated rotationSteps.toNat 1 j
        ⟨minX, minY, maxX, maxY⟩).length) :
    penroseP2Floats scale rotationSteps depth minX minY maxX maxY =
      FloatArray.emptyWithCapacity 0 := by
  unfold penroseP2Floats penroseP2Checked
  simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
  rw [p2_loop_limit _ _ _ _ _ hj0 hj hprev hbad]
  rfl

private theorem exists_first_exceed (P : Nat → Prop) [DecidablePred P]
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

/-- A valid request returns empty if any subdivision level exceeds the limit. -/
theorem penroseP2Floats_eq_empty_of_limit
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float)
    (hvalid : (!allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY) = false)
    (hex : ∃ j, 0 < j ∧ j ≤ depth.toNat ∧
      maxP2Halves <
        (Tessella.Native.P2.generateHalvesPrunedRotated rotationSteps.toNat 1 j
          ⟨minX, minY, maxX, maxY⟩).length) :
    penroseP2Floats scale rotationSteps depth minX minY maxX maxY =
      FloatArray.emptyWithCapacity 0 := by
  obtain ⟨j, hj0, hj, hbad⟩ := hex
  obtain ⟨j₀, hj₀0, hj₀le, hmin, hbad₀⟩ :=
    exists_first_exceed
      (fun t => maxP2Halves <
        (Tessella.Native.P2.generateHalvesPrunedRotated rotationSteps.toNat 1 t
          ⟨minX, minY, maxX, maxY⟩).length)
      hj0 hbad
  apply penroseP2Floats_eq_empty_first_limit scale rotationSteps depth minX minY maxX maxY hvalid
    j₀ hj₀0 (Nat.le_trans hj₀le hj) ?_ hbad₀
  intro t ht htj
  have hnot := hmin t ht htj
  omega

/-- The checked P2 export rejects a request exceeding the half-count limit. -/
theorem penroseP2Checked_eq_none_of_limit
    (scale : Float) (rotationSteps depth : UInt32)
    (minX minY maxX maxY : Float)
    (hvalid : (!allFinite [scale, minX, minY, maxX, maxY] ||
      scale <= 0.0 || maxP2Depth < depth || maxP2RotationSteps < rotationSteps ||
      maxX < minX || maxY < minY) = false)
    (hex : ∃ j, 0 < j ∧ j ≤ depth.toNat ∧
      maxP2Halves <
        (Tessella.Native.P2.generateHalvesPrunedRotated rotationSteps.toNat 1 j
          ⟨minX, minY, maxX, maxY⟩).length) :
    penroseP2Checked scale rotationSteps depth minX minY maxX maxY = none := by
  obtain ⟨j, hj0, hj, hbad⟩ := hex
  obtain ⟨j₀, hj₀0, hj₀le, hmin, hbad₀⟩ :=
    exists_first_exceed
      (fun t => maxP2Halves <
        (Tessella.Native.P2.generateHalvesPrunedRotated rotationSteps.toNat 1 t
          ⟨minX, minY, maxX, maxY⟩).length)
      hj0 hbad
  have hprev : ∀ t, 0 < t → t < j₀ →
      (Tessella.Native.P2.generateHalvesPrunedRotated rotationSteps.toNat 1 t
        ⟨minX, minY, maxX, maxY⟩).length ≤ maxP2Halves := by
    intro t ht htj
    have hnot := hmin t ht htj
    omega
  unfold penroseP2Checked
  simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
  rw [p2_loop_limit _ _ j₀ _ none hj₀0 (Nat.le_trans hj₀le hj) hprev hbad₀]
  rfl

end Tessella.Native
