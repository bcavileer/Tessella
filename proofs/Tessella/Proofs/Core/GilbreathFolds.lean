module

public import Tessella.Proofs.Core.GilbreathWindow

/-!
# Folds, corner folds and separation

The fold {lit}`x ↦ |x - c|` turns {lit}`[0, c]` over onto itself and translates
{lit}`[c, ∞)` onto {lit}`[0, ∞)`. Every entry of the triangle is a fold of a corner entry
through a diagonal of creases ({lit}`corner_right`, {lit}`corner_left`), and folds move two
consecutive integers to two consecutive integers ({lit}`fold_succ`). Together these give
separation: the values of one entry that put another entry in {lit}`{0, d}` with
{lit}`d ≥ 2` never include two consecutive integers ({lit}`separation_left`,
{lit}`separation_right`). That is Chase, Hunter and Tao's Lemma 3.11 (arXiv 2607.08712),
the base of their tower argument.

The fold facts are Lemma 2.2 of Perez Ibarra and Flores Rodriguez (arXiv 2612.17568), and
{lit}`hole_of_not_test` is the explicit point outside the window in their Proposition 2.3:
when the completeness test fails, the prefix sum up to the deepest failing entry is a hole.
-/

@[expose] public section

namespace Tessella.Proofs.GilbreathFolds

open Tessella.Exact.Gilbreath Tessella.Proofs.Gilbreath Tessella.Proofs.GilbreathWindow

theorem absDiff_comm (a b : ℕ) : absDiff a b = absDiff b a := by
  unfold absDiff; split <;> split <;> omega

/-! ## Folds -/

theorem fold_append (l₁ l₂ : List ℕ) (x : ℕ) : fold (l₁ ++ l₂) x = fold l₂ (fold l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons d ds ih => exact ih _

/-- Folds send consecutive integers to consecutive integers. -/
theorem fold_absDiff_one (w : List ℕ) {x y : ℕ} (h : absDiff x y = 1) :
    absDiff (fold w x) (fold w y) = 1 := by
  induction w generalizing x y with
  | nil => exact h
  | cons d ds ih =>
    apply ih
    unfold absDiff at *; split at h <;> split <;> split <;> split <;> omega

theorem fold_succ (w : List ℕ) (v : ℕ) : absDiff (fold w (v + 1)) (fold w v) = 1 :=
  fold_absDiff_one w (by unfold absDiff; split <;> omega)

theorem fold_parity (w : List ℕ) (v : ℕ) : fold w v % 2 = (v + w.sum) % 2 := by
  induction w generalizing v with
  | nil => simp [fold]
  | cons d ds ih =>
    simp only [fold, List.sum_cons]
    rw [ih]; unfold absDiff; split <;> omega

theorem fold_ge (w : List ℕ) (v : ℕ) : v - w.sum ≤ fold w v := by
  induction w generalizing v with
  | nil => simp [fold]
  | cons d ds ih =>
    simp only [fold, List.sum_cons]
    have h1 : v - d ≤ absDiff v d := by unfold absDiff; split <;> omega
    have := ih (absDiff v d); omega

/-- Beyond the sum of the creases a fold is a translation. -/
theorem fold_of_le {w : List ℕ} {v : ℕ} (h : w.sum ≤ v) : fold w v = v - w.sum := by
  induction w generalizing v with
  | nil => simp [fold]
  | cons d ds ih =>
    simp only [fold, List.sum_cons] at *
    rw [ih (by unfold absDiff; split <;> omega)]
    unfold absDiff; split <;> omega

/-! ## The window -/

theorem fold_sum (w : List ℕ) : fold w w.sum = 0 := by rw [fold_of_le le_rfl]; simp

theorem fold_sum_succ (w : List ℕ) : fold w (w.sum + 1) = 1 := by
  rw [fold_of_le (by omega)]; omega

/-- The valid set lies in {lit}`[0, Σ w + 1]`. -/
theorem le_of_fold_le_one {w : List ℕ} {v : ℕ} (h : fold w v ≤ 1) : v ≤ w.sum + 1 := by
  have := fold_ge w v; omega

/-- The deepest entry that fails the completeness test makes a hole: the prefix sum above
it folds to {lit}`0` there and then lands at least 2. -/
theorem hole_of_not_test {w : List ℕ} {r : ℕ} (hr : r < w.length)
    (hfail : ¬ w[r] ≤ 1 + (w.drop (r + 1)).sum) (hdeep : Test (w.drop (r + 1))) :
    2 ≤ fold w (w.take r).sum := by
  have hsplit : w = w.take r ++ (w[r] :: w.drop (r + 1)) := by
    rw [← List.drop_eq_getElem_cons hr, List.take_append_drop]
  have hfold : fold w (w.take r).sum = fold (w.drop (r + 1)) w[r] := by
    calc fold w (w.take r).sum
        = fold (w.take r ++ (w[r] :: w.drop (r + 1))) (w.take r).sum := by rw [← hsplit]
      _ = fold (w.drop (r + 1)) w[r] := by
          rw [fold_append, fold_sum]; simp only [fold]
          congr 1
  rw [hfold]
  have hc := (complete_iff _).mpr hdeep w[r]
  by_contra hlt
  exact hfail (by have := hc.mp (by omega); omega)

/-- If the test fails there is a deepest failing entry. -/
theorem exists_deepest_failure {w : List ℕ} (h : ¬ Test w) :
    ∃ r, ∃ hr : r < w.length, ¬ w[r] ≤ 1 + (w.drop (r + 1)).sum ∧ Test (w.drop (r + 1)) := by
  induction w with
  | nil => exact absurd trivial h
  | cons d ds ih =>
    by_cases hds : Test ds
    · refine ⟨0, by simp, ?_, by simpa using hds⟩
      intro hd; exact h ⟨by simpa using hd, hds⟩
    · obtain ⟨r, hr, hf, ht⟩ := ih hds
      exact ⟨r + 1, by simp; omega, by simpa using hf, by simpa using ht⟩

/-- An incomplete antidiagonal has a hole at most its sum. -/
theorem exists_hole {w : List ℕ} (h : ¬ Test w) : ∃ v ≤ w.sum, 2 ≤ fold w v := by
  obtain ⟨r, hr, hf, ht⟩ := exists_deepest_failure h
  refine ⟨(w.take r).sum, ?_, hole_of_not_test hr hf ht⟩
  have := congrArg List.sum (List.take_append_drop r w)
  rw [List.sum_append] at this; omega

/-! ## Corner folds -/

/-- A fold through {lit}`w 0, …, w (I - 1)` follows any orbit that obeys the fold rule. -/
theorem fold_range (x w : ℕ → ℕ) (I : ℕ) (h : ∀ r < I, x (r + 1) = absDiff (x r) (w r)) :
    fold ((List.range I).map w) (x 0) = x I := by
  induction I with
  | zero => rfl
  | succ I ih =>
    rw [List.range_succ, List.map_append, fold_append, ih fun r hr => h r (by omega)]
    simp [fold, h I (by omega)]

/-- The creases along the right antidiagonal ending above {lit}`(I, j)`. -/
def rightDiag (a : ℕ → ℕ) (j I : ℕ) : List ℕ := (List.range I).map fun r => val a r (j + I - 1 - r)

/-- The creases along the left diagonal issued from {lit}`a (j + 1)`. -/
def leftDiag (a : ℕ → ℕ) (j I : ℕ) : List ℕ := (List.range I).map fun r => val a r (j + 1)

/-- The entry at {lit}`(I, j)` is the right corner {lit}`a (j + I)` folded down the
antidiagonal. -/
theorem corner_right (a : ℕ → ℕ) (j I : ℕ) : val a I j = fold (rightDiag a j I) (a (j + I)) := by
  have := fold_range (fun r => val a r (j + I - r)) (fun r => val a r (j + I - 1 - r)) I
    (fun r hr => by
      rw [show j + I - r = (j + I - (r + 1)) + 1 by omega,
        show j + I - 1 - r = j + I - (r + 1) by omega, val_succ, absDiff_comm])
  simpa [rightDiag] using this.symm

/-- The entry at {lit}`(I, j)` is the left corner {lit}`a j` folded down the left diagonal
of {lit}`a (j + 1)`. -/
theorem corner_left (a : ℕ → ℕ) (j I : ℕ) : val a I j = fold (leftDiag a j I) (a j) := by
  have := fold_range (fun r => val a r j) (fun r => val a r (j + 1)) I
    (fun r _ => by simp only [val_succ])
  simpa [leftDiag] using this.symm

theorem rightDiag_congr {a b : ℕ → ℕ} {j I : ℕ} (h : ∀ k, j ≤ k → k < j + I → a k = b k) :
    rightDiag a j I = rightDiag b j I := by
  unfold rightDiag
  refine List.map_congr_left fun r hr => ?_
  simp at hr
  exact val_congr fun k h₁ h₂ => h k (by omega) (by omega)

theorem leftDiag_congr {a b : ℕ → ℕ} {j I : ℕ} (h : ∀ k, j < k → k ≤ j + I → a k = b k) :
    leftDiag a j I = leftDiag b j I := by
  unfold leftDiag
  refine List.map_congr_left fun r hr => ?_
  simp at hr
  exact val_congr fun k h₁ h₂ => h k (by omega) (by omega)

/-! ## Separation -/

theorem not_both_mem {x y d : ℕ} (hd : 2 ≤ d) (h : absDiff x y = 1) :
    ¬ ((x = 0 ∨ x = d) ∧ (y = 0 ∨ y = d)) := by
  rintro ⟨hx | hx, hy | hy⟩ <;> subst hx <;> subst hy <;> unfold absDiff at h <;>
    split at h <;> omega

/-- Changing the left corner {lit}`a j`: no two consecutive values put {lit}`(I, j)` in
{lit}`{0, d}`. -/
theorem separation_left (a : ℕ → ℕ) (j I d : ℕ) (hd : 2 ≤ d) (v : ℕ) :
    ¬ ((val (replaceAt a j v) I j = 0 ∨ val (replaceAt a j v) I j = d) ∧
      (val (replaceAt a j (v + 1)) I j = 0 ∨ val (replaceAt a j (v + 1)) I j = d)) := by
  have hw : ∀ u, val (replaceAt a j u) I j = fold (leftDiag a j I) u := fun u => by
    rw [corner_left, leftDiag_congr (b := a) fun k hk _ => by simp [replaceAt]; omega]
    simp [replaceAt]
  rw [hw, hw]
  intro h
  exact not_both_mem hd (by rw [absDiff_comm]; exact fold_succ _ v) h

/-- Changing the right corner {lit}`a (j + I)`: no two consecutive values put
{lit}`(I, j)` in {lit}`{0, d}`. -/
theorem separation_right (a : ℕ → ℕ) (j I d : ℕ) (hd : 2 ≤ d) (v : ℕ) :
    ¬ ((val (replaceAt a (j + I) v) I j = 0 ∨ val (replaceAt a (j + I) v) I j = d) ∧
      (val (replaceAt a (j + I) (v + 1)) I j = 0 ∨
        val (replaceAt a (j + I) (v + 1)) I j = d)) := by
  have hw : ∀ u, val (replaceAt a (j + I) u) I j = fold (rightDiag a j I) u := fun u => by
    rw [corner_right, rightDiag_congr (b := a) fun k _ hk => by simp [replaceAt]; omega]
    simp [replaceAt]
  rw [hw, hw]
  intro h
  exact not_both_mem hd (by rw [absDiff_comm]; exact fold_succ _ v) h

/-! ## Checks on small cases -/

example : fold [3, 1, 2] 6 = 0 := by decide
example : fold [3, 1, 2] 7 = 1 := by decide
-- [5, 1, 1] fails the test at index 0: the prefix sum 0 is a hole.
example : 2 ≤ fold [5, 1, 1] 0 := by decide
example : val (fun k => [1, 2, 4, 2, 4].getD k 0) 3 1 =
    fold (rightDiag (fun k => [1, 2, 4, 2, 4].getD k 0) 1 3) 4 := by decide
example : val (fun k => [1, 2, 4, 2, 4].getD k 0) 3 1 =
    fold (leftDiag (fun k => [1, 2, 4, 2, 4].getD k 0) 1 3) 2 := by decide

end Tessella.Proofs.GilbreathFolds
