module

public import Tessella.Proofs.Core.Gilbreath

/-!
# The window of valid next gaps

After the entries {lit}`a 0, …, a e`, the last antidiagonal of the triangle is
{lit}`d k = val a k (e - k)` for {lit}`k ≤ e`. Replacing {lit}`a (e + 1)` by {lit}`y`, the new
left-diagonal entry is obtained by folding: {lit}`x 0 = y`, {lit}`x (k + 1) = |x k - d k|`,
and the entry is {lit}`x (e + 1)` ({lit}`fold_antidiag`).

Call the antidiagonal complete when the values {lit}`y` that make this entry at most 1
are exactly {lit}`0, …, 1 + Σ d`, with no holes (Muney's interval completeness). This file
proves that completeness is equivalent to a test that reads the antidiagonal once:
{lit}`d k ≤ 1 + Σ_{j > k} d j` for every {lit}`k` ({lit}`complete_iff`).

This is Muney's Theorem 20 (arXiv 2606.23721), in the form of Proposition 2.3 of
Perez Ibarra and Flores Rodriguez (arXiv 2612.17568). Both directions are short. If the
test holds, the valid set grows from {lit}`[0, 1]` by one interval step per entry. If some
entry is too large, the deepest such entry removes {lit}`0` from the valid set at its
level, and a hole is never refilled further up.

Perez Ibarra and Flores Rodriguez use the top row {lit}`(p_{j+3} - p_{j+2})/2 - 1`, one less
than the halved gaps used here; all lower rows agree. On the halved gaps the test is their
stronger check (the top entry counted one higher), which they ran for every antidiagonal
below {lit}`10^9` (Remark 10.4(a)). {lit}`test_append` justifies checking only the first rows.
-/

@[expose] public section

namespace Tessella.Proofs.GilbreathWindow

open Tessella.Exact.Gilbreath Tessella.Proofs.Gilbreath

/-- Fold a value through an antidiagonal, top entry first. -/
def fold : List ℕ → ℕ → ℕ
  | [], x => x
  | d :: ds, x => fold ds (absDiff x d)

/-- The valid set is exactly {lit}`0, …, 1 + Σ d`. -/
def Complete (ds : List ℕ) : Prop := ∀ y, fold ds y ≤ 1 ↔ y ≤ 1 + ds.sum

/-- Every entry is at most one more than the sum of the entries after it. -/
def Test : List ℕ → Prop
  | [] => True
  | d :: ds => d ≤ 1 + ds.sum ∧ Test ds

theorem complete_nil : Complete [] := fun y => by simp [fold]

theorem absDiff_le_iff {x d s : ℕ} (hd : d ≤ s) : absDiff x d ≤ s ↔ x ≤ d + s := by
  unfold absDiff; split <;> omega

/-- Completeness is equivalent to the one-pass test. -/
theorem complete_iff (ds : List ℕ) : Complete ds ↔ Test ds := by
  induction ds with
  | nil => exact ⟨fun _ => trivial, fun _ => complete_nil⟩
  | cons d ds ih =>
    constructor
    · intro h
      -- The tail is complete: shift by `d`.
      have ht : Complete ds := by
        intro z
        have := h (d + z)
        have hz : absDiff (d + z) d = z := by unfold absDiff; split <;> omega
        simp only [fold, hz, List.sum_cons] at this
        rw [this]; omega
      refine ⟨?_, ih.mp ht⟩
      -- `y = 0` is valid, so `d` is valid for the tail.
      have h0 := (h 0).mpr (by omega)
      have hd : absDiff 0 d = d := by unfold absDiff; split <;> omega
      simp only [fold, hd] at h0
      exact (ht d).mp h0
    · rintro ⟨hd, ht⟩ y
      have hc := ih.mpr ht
      simp only [fold, List.sum_cons]
      rw [hc, absDiff_le_iff hd]
      omega

/-- Truncation: if the first entries pass the test and every later entry is 0 or 1, the
whole antidiagonal passes. This is what a check limited to the first {lit}`K` rows uses
once row {lit}`K - 1` has no entry above 1. -/
theorem test_append {l₁ l₂ : List ℕ} (h₁ : Test l₁) (h₂ : ∀ x ∈ l₂, x ≤ 1) :
    Test (l₁ ++ l₂) := by
  induction l₁ with
  | nil =>
    induction l₂ with
    | nil => trivial
    | cons x xs ih =>
      exact ⟨by have := h₂ x (by simp); omega,
        ih (fun z hz => h₂ z (by simp [hz]))⟩
  | cons d ds ih =>
    obtain ⟨hd, hds⟩ := h₁
    refine ⟨?_, ih hds⟩
    show d ≤ 1 + (ds ++ l₂).sum
    rw [List.sum_append]; omega

/-- The last antidiagonal after {lit}`a 0, …, a e`, top entry first. -/
def antidiag (a : ℕ → ℕ) (e : ℕ) : List ℕ := (List.range (e + 1)).map fun k => val a k (e - k)

/-- Replace the entry at {lit}`n` by {lit}`y`. -/
def replaceAt (a : ℕ → ℕ) (n y : ℕ) : ℕ → ℕ := fun j => if j = n then y else a j

/-- Folding stage by stage: after {lit}`k` entries of the antidiagonal, the value is the
entry in row {lit}`k`, column {lit}`e + 1 - k` of the modified triangle. -/
theorem fold_stage (a : ℕ → ℕ) (e y : ℕ) (k : ℕ) (hk : k ≤ e + 1) :
    fold (((List.range (e + 1)).map fun k => val a k (e - k)).drop k)
        (val (replaceAt a (e + 1) y) k (e + 1 - k)) =
      val (replaceAt a (e + 1) y) (e + 1) 0 := by
  obtain ⟨m, hm⟩ : ∃ m, e + 1 - k = m := ⟨_, rfl⟩
  induction m generalizing k with
  | zero =>
    have : k = e + 1 := by omega
    subst this
    rw [List.drop_of_length_le (by simp)]
    simp [fold]
  | succ m ih =>
    have hk' : k < e + 1 := by omega
    rw [List.drop_eq_getElem_cons (by simpa using hk')]
    simp only [List.getElem_map, List.getElem_range, fold]
    have hleft : val (replaceAt a (e + 1) y) k (e - k) = val a k (e - k) :=
      val_congr fun j _ hj => by simp [replaceAt]; omega
    have hstep : absDiff (val (replaceAt a (e + 1) y) k (e + 1 - k)) (val a k (e - k)) =
        val (replaceAt a (e + 1) y) (k + 1) (e + 1 - (k + 1)) := by
      have he : e + 1 - k = (e + 1 - (k + 1)) + 1 := by omega
      rw [val_succ, he, show e + 1 - (k + 1) = e - k by omega, hleft]
      unfold absDiff; split <;> split <;> omega
    rw [hstep]
    exact ih (k + 1) (by omega) (by omega)

/-- Replacing {lit}`a (e + 1)` by {lit}`y`, the new left-diagonal entry is the fold of
{lit}`y` through the last antidiagonal. -/
theorem fold_antidiag (a : ℕ → ℕ) (e y : ℕ) :
    fold (antidiag a e) y = val (replaceAt a (e + 1) y) (e + 1) 0 := by
  have := fold_stage a e y 0 (by omega)
  simpa [antidiag, replaceAt] using this

/-- If the antidiagonal passes the test, the values of the next entry that keep the
new left-diagonal entry at most 1 are exactly {lit}`0, …, 1 + Σ d`. -/
theorem window_of_test {a : ℕ → ℕ} {e : ℕ} (h : Test (antidiag a e)) (y : ℕ) :
    val (replaceAt a (e + 1) y) (e + 1) 0 ≤ 1 ↔ y ≤ 1 + (antidiag a e).sum := by
  rw [← fold_antidiag]; exact (complete_iff _).mpr h y

end Tessella.Proofs.GilbreathWindow
