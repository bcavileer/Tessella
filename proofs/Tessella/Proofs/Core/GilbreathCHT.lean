module

public import Tessella.Proofs.Core.Gilbreath

/-!
# The Chase–Hunter–Tao criterion against the sequence triangle

Chase, Hunter and Tao (arXiv:2607.08712, Theorem 1.6) give a deterministic
criterion: a finite row with small entries, no long runs of zeros and no long,
shallow blocks valued in {lit}`{0, d}` has a bottom vertex in {lit}`{0, 1}`.
guido-91's {lit}`proth-gilbreath-lean` (Apache-2.0) states and proves it over
finite lists with the definitions {lit}`diffList`, {lit}`diffIter` and {lit}`arr`.

This file restates those definitions, with the same names, bodies and indexing (columns
counted from 1), and proves that they agree with {lit}`val` on the sequence
triangle. Each of the three axioms (i)–(iii) then has a sequence form that
refers to {lit}`val` only, so a measurement of {lit}`val` on the halved prime gaps
checks exactly the hypotheses of the formal statement.

The criterion itself is proved in {lit}`GilbreathCriterion`, as
{lit}`deterministic_criterion_seq` and {lit}`deterministic_criterion_list`.
-/

@[expose] public section

namespace Tessella.Proofs.GilbreathCHT

open Tessella.Exact.Gilbreath Tessella.Proofs.Gilbreath

/-! ## The list definitions -/

/-- Absolute difference, as in guido-91's {lit}`Basico.lean`. -/
def chtAbsDiff (x y : ℕ) : ℕ := if x ≥ y then x - y else y - x

/-- Absolute differences of consecutive entries. -/
def diffList : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | x :: y :: rest => chtAbsDiff x y :: diffList (y :: rest)

/-- {lit}`n` iterations of {lit}`diffList`. -/
def diffIter : ℕ → List ℕ → List ℕ
  | 0, l => l
  | n + 1, l => diffIter n (diffList l)

/-- The entry {lit}`a_(i,j)`, with {lit}`j` counted from 1. -/
def arr (a : List ℕ) (i j : ℕ) : ℕ := (diffIter i a).getD (j - 1) 0

/-! ## Agreement with the sequence triangle -/

theorem chtAbsDiff_eq (x y : ℕ) : chtAbsDiff x y = absDiff x y := by
  unfold chtAbsDiff absDiff; split_ifs <;> omega

theorem diffList_eq_diffRow : ∀ l : List ℕ, diffList l = diffRow l
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    rw [diffList, diffList_eq_diffRow (y :: rest), chtAbsDiff_eq]
    simp [diffRow]

theorem diffIter_eq_row (n : ℕ) (l : List ℕ) : diffIter n l = row l n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [diffIter, ih, diffList_eq_diffRow, row_succ']

/-- Inside the triangle, {lit}`arr` is {lit}`val` on the list read as a sequence. -/
theorem arr_eq_val (a : List ℕ) (i j : ℕ) (hj : 1 ≤ j) (hij : i + j ≤ a.length) :
    arr a i j = val (fun n => a.getD n 0) i (j - 1) := by
  have h := row_eq_val a i (j - 1) (by omega)
  rw [arr, diffIter_eq_row, List.getD_eq_getElem?_getD, h, Option.getD_some]

/-- The first {lit}`N` entries of a sequence, as a list. -/
def prefixList (b : ℕ → ℕ) (N : ℕ) : List ℕ := (List.range N).map b

theorem length_prefixList (b : ℕ → ℕ) (N : ℕ) : (prefixList b N).length = N := by
  simp [prefixList]

/-- On a prefix of a sequence, {lit}`arr` is {lit}`val` of the sequence itself. -/
theorem arr_prefixList (b : ℕ → ℕ) (N i j : ℕ) (hj : 1 ≤ j) (hij : i + j ≤ N) :
    arr (prefixList b N) i j = val b i (j - 1) := by
  rw [arr_eq_val _ _ _ hj (by rwa [length_prefixList])]
  refine val_congr fun k _ hk => ?_
  simp [prefixList, List.getD_eq_getElem?_getD, show k < N by omega]

/-! ## The three axioms on sequences

The list forms are guido-91's {lit}`NoLargeInitialValues`, {lit}`NoLongZeroBlock` and
{lit}`NoShallowTwoValuedBlock`, restated verbatim. The sequence forms use
0-based columns {lit}`c = j - 1`. -/

def NoLargeInitialValues (a : List ℕ) (M : ℕ) : Prop :=
  ∀ x ∈ a, x ≤ 2 ^ M

def NoLongZeroBlock (a : List ℕ) (N L : ℕ) : Prop :=
  ¬ ∃ i j, i ≤ N - L ∧ 1 ≤ j ∧ j ≤ N - i - L + 1 ∧ ∀ t < L, arr a i (j + t) = 0

def NoShallowTwoValuedBlock (a : List ℕ) (N N' M : ℕ) (R : ℕ → ℕ) : Prop :=
  ¬ ∃ m d i k j, 1 ≤ m ∧ m ≤ M ∧ 2 ^ (M - m) < d ∧ d ≤ 2 ^ (M - m + 1) ∧
      i ≤ 2 * R (m - 1) ∧ R m - 3 * R (m - 1) ≤ k ∧ N' ≤ j ∧ j ≤ N - i - k ∧
      ∀ t < k, (arr a i (j + t) = 0 ∨ arr a i (j + t) = d)

/-- Axiom (i) on a sequence: the first {lit}`N` entries are at most {lit}`2^M`. -/
def SeqNoLargeInitialValues (b : ℕ → ℕ) (N M : ℕ) : Prop :=
  ∀ c < N, b c ≤ 2 ^ M

/-- Axiom (ii) on a sequence: no run of {lit}`L` zeros inside the first {lit}`N` columns
of any row deep enough to hold one. -/
def SeqNoLongZeroBlock (b : ℕ → ℕ) (N L : ℕ) : Prop :=
  ∀ i c, i ≤ N - L → c + i + L ≤ N → ∃ t < L, val b i (c + t) ≠ 0

/-- Axiom (iii) on a sequence. -/
def SeqNoShallowTwoValuedBlock (b : ℕ → ℕ) (N N' M : ℕ) (R : ℕ → ℕ) : Prop :=
  ∀ m d i k c, 1 ≤ m → m ≤ M → 2 ^ (M - m) < d → d ≤ 2 ^ (M - m + 1) →
    i ≤ 2 * R (m - 1) → R m - 3 * R (m - 1) ≤ k → N' ≤ c + 1 → c + 1 + i + k ≤ N →
    ∃ t < k, val b i (c + t) ≠ 0 ∧ val b i (c + t) ≠ d

theorem noLargeInitialValues_iff (b : ℕ → ℕ) (N M : ℕ) :
    NoLargeInitialValues (prefixList b N) M ↔ SeqNoLargeInitialValues b N M := by
  simp [NoLargeInitialValues, SeqNoLargeInitialValues, prefixList]

theorem noLongZeroBlock_iff (b : ℕ → ℕ) (N L : ℕ) (hLN : L ≤ N) :
    NoLongZeroBlock (prefixList b N) N L ↔ SeqNoLongZeroBlock b N L := by
  constructor
  · intro h i c hi hc
    by_contra hne
    push Not at hne
    refine h ⟨i, c + 1, hi, by omega, by omega, fun t ht => ?_⟩
    rw [arr_prefixList _ _ _ _ (by omega) (by omega)]
    simpa using hne t ht
  · rintro h ⟨i, j, hi, hj, hjN, hz⟩
    obtain ⟨t, ht, hne⟩ := h i (j - 1) hi (by omega)
    apply hne
    have := hz t ht
    rw [arr_prefixList _ _ _ _ (by omega) (by omega)] at this
    rwa [show j + t - 1 = j - 1 + t by omega] at this

theorem noShallowTwoValuedBlock_iff (b : ℕ → ℕ) (N N' M : ℕ) (R : ℕ → ℕ) (hN' : 1 ≤ N') :
    NoShallowTwoValuedBlock (prefixList b N) N N' M R ↔ SeqNoShallowTwoValuedBlock b N N' M R := by
  constructor
  · intro h m d i k c hm hmM hd1 hd2 hi hk hc hcN
    by_contra hne
    push Not at hne
    refine h ⟨m, d, i, k, c + 1, hm, hmM, hd1, hd2, hi, hk, hc, by omega, fun t ht => ?_⟩
    rw [arr_prefixList _ _ _ _ (by omega) (by omega)]
    rw [show c + 1 + t - 1 = c + t by omega]
    by_cases h0 : val b i (c + t) = 0
    · exact Or.inl h0
    · exact Or.inr (hne t ht h0)
  · rintro h ⟨m, d, i, k, j, hm, hmM, hd1, hd2, hi, hk, hj, hjN, hz⟩
    obtain ⟨t, ht, h0, hd⟩ := h m d i k (j - 1) hm hmM hd1 hd2 hi hk (by omega) (by omega)
    have := hz t ht
    rw [arr_prefixList _ _ _ _ (by omega) (by omega),
      show j + t - 1 = j - 1 + t by omega] at this
    rcases this with h' | h' <;> contradiction

/-- The bottom vertex of guido-91's array is the head of row {lit}`N - 1`. -/
theorem arr_bottom (b : ℕ → ℕ) (N : ℕ) (hN : 1 ≤ N) :
    arr (prefixList b N) (N - 1) 1 = val b (N - 1) 0 :=
  arr_prefixList b N (N - 1) 1 le_rfl (by omega)

end Tessella.Proofs.GilbreathCHT
