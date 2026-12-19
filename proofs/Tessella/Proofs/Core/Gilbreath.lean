module

public import Tessella.Exact.Gilbreath
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic

/-!
# Gilbreath's difference triangle

Facts about the difference rule on any sequence of natural numbers, stated on
infinite sequences {lit}`a : ℕ → ℕ`. The primes enter only as the first row.

* Locality: an entry depends only on the entries of the first row above it.
* Rows never grow, so entries at most {lit}`M` stay in {lit}`0, …, M`.
* On values in {lit}`{0, d}` the rule is exclusive or of an entry and its right
  neighbour: Wolfram's rule 102 (not rule 90, which uses the left and right neighbours).
* Parity: an even head followed by odd entries gives odd heads and even entries below.
* The wall: the set of sequences {lit}`1` followed only by {lit}`0`s and {lit}`2`s is
  invariant, and a finite wall of length {lit}`m` keeps the head 1 for {lit}`m` more rows.
* A finite certificate that some row is a wall gives the head 1 in every row of the finite triangle.
-/

public section

namespace Tessella.Proofs.Gilbreath

open Tessella.Exact.Gilbreath

/-! ## Basic facts -/

theorem absDiff_le {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) : absDiff a b ≤ M := by
  unfold absDiff; split <;> omega

theorem even_absDiff_iff {a b : ℕ} : Even (absDiff a b) ↔ (Even a ↔ Even b) := by
  unfold absDiff
  split
  · rw [Nat.even_sub (by assumption)]; exact Iff.comm
  · rw [Nat.even_sub (by omega)]

@[simp] theorem val_zero (a : ℕ → ℕ) : val a 0 = a := rfl

@[simp] theorem val_succ (a : ℕ → ℕ) (i j : ℕ) :
    val a (i + 1) j = absDiff (val a i j) (val a i (j + 1)) := rfl

theorem val_add (a : ℕ → ℕ) (r k : ℕ) : val a (r + k) = val (val a r) k := by
  induction k with
  | zero => rfl
  | succ k ih => funext j; simp [← Nat.add_assoc, ih]

/-- Locality: the entry in row {lit}`i`, column {lit}`j` depends only on
{lit}`a j, …, a (j + i)`. -/
theorem val_congr {a b : ℕ → ℕ} {i j : ℕ} (h : ∀ k, j ≤ k → k ≤ j + i → a k = b k) :
    val a i j = val b i j := by
  induction i generalizing j with
  | zero => exact h j le_rfl (by omega)
  | succ i ih =>
    simp only [val_succ]
    rw [ih fun k h₁ h₂ => h k h₁ (by omega), ih fun k h₁ h₂ => h k (by omega) (by omega)]

/-! ## Rows never grow -/

/-- If every entry of the first row is at most {lit}`M`, so is every entry below it. -/
theorem val_le {a : ℕ → ℕ} {M : ℕ} (h : ∀ j, a j ≤ M) (i j : ℕ) : val a i j ≤ M := by
  induction i generalizing j with
  | zero => exact h j
  | succ i ih => exact absDiff_le (ih j) (ih (j + 1))

/-! ## Two values: rule 102 -/

/-- On two values {lit}`0` and {lit}`d`, the difference is {lit}`d` exactly when the
two entries differ: the rule is exclusive or. -/
theorem twoValued_xor {d a b : ℕ} (ha : a = 0 ∨ a = d) (hb : b = 0 ∨ b = d) :
    absDiff a b = if a = b then 0 else d := by
  unfold absDiff
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> split_ifs <;> omega

/-! ## Parity -/

/-- If the first entry is even and every other entry is odd, then in every later row
the first entry is odd and every other entry is even. -/
theorem val_parity {a : ℕ → ℕ} (h0 : Even (a 0)) (h : ∀ j, 1 ≤ j → Odd (a j)) :
    ∀ i, 1 ≤ i → Odd (val a i 0) ∧ ∀ j, 1 ≤ j → Even (val a i j) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [val_succ, val_zero, ← Nat.not_even_iff_odd, even_absDiff_iff]
      have := h 1 le_rfl
      rw [← Nat.not_even_iff_odd] at this
      tauto
    · simp only [val_succ, val_zero, even_absDiff_iff]
      have h₁ := h j hj; have h₂ := h (j + 1) (by omega)
      rw [← Nat.not_even_iff_odd] at h₁ h₂
      tauto
  | succ i hi ih =>
    obtain ⟨ih0, ih⟩ := ih
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [val_succ, ← Nat.not_even_iff_odd, even_absDiff_iff]
      have := ih 1 le_rfl
      rw [← Nat.not_even_iff_odd] at ih0
      tauto
    · simp only [val_succ, even_absDiff_iff]
      have h₁ := ih j hj; have h₂ := ih (j + 1) (by omega)
      tauto

/-- The parity pattern for the primes: in every row after the first, the first entry
is odd and every other entry is even. -/
theorem primes_val_parity :
    ∀ i, 1 ≤ i → Odd (val (Nat.nth Nat.Prime) i 0) ∧
      ∀ j, 1 ≤ j → Even (val (Nat.nth Nat.Prime) i j) := by
  refine val_parity (by simp [Nat.nth_prime_zero_eq_two]) fun j hj => ?_
  refine (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j).odd_of_ne_two ?_
  have := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < j by omega)
  rw [Nat.nth_prime_zero_eq_two] at this
  omega

/-- Trial division up to the square root decides primality. -/
theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hle => h m ⟨hm, ?_⟩⟩
    omega
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m ⟨hm, hlt⟩ => h m hm ?_⟩
    omega

/-! ## The wall -/

/-- A wall: the head is 1 and every later entry is 0 or 2. -/
@[expose] def Wall (b : ℕ → ℕ) : Prop := b 0 = 1 ∧ ∀ j, 1 ≤ j → b j = 0 ∨ b j = 2

/-- The difference step maps walls to walls. -/
theorem wall_invariant {b : ℕ → ℕ} (h : Wall b) : Wall (step b) := by
  obtain ⟨h0, h⟩ := h
  refine ⟨?_, fun j hj => ?_⟩
  · unfold step absDiff; rcases h 1 le_rfl with h1 | h1 <;> simp [h0, h1]
  · unfold step absDiff
    rcases h j hj with h1 | h1 <;> rcases h (j + 1) (by omega) with h2 | h2 <;> simp [h1, h2]

/-- If some row is a wall, every later row starts with 1. -/
theorem gilbreath_of_wall {a : ℕ → ℕ} {r : ℕ} (h : Wall (val a r)) :
    ∀ i, r ≤ i → val a i 0 = 1 := by
  intro i hi
  suffices Wall (val a i) from this.1
  induction i, hi using Nat.le_induction with
  | base => exact h
  | succ i _ ih => exact wall_invariant ih

/-- The finite shadow of the wall: if row {lit}`r` is 1 followed by {lit}`m` entries,
each 0 or 2, then rows {lit}`r` to {lit}`r + m` start with 1. -/
theorem wall_prefix {a : ℕ → ℕ} {r m : ℕ} (h0 : val a r 0 = 1)
    (h : ∀ j, 1 ≤ j → j ≤ m → val a r j = 0 ∨ val a r j = 2) :
    ∀ i, r ≤ i → i ≤ r + m → val a i 0 = 1 := by
  intro i hri him
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hri
  let b : ℕ → ℕ := fun j => if j ≤ m then val a r j else 0
  have hb : Wall b := ⟨by simp [b, h0], fun j hj => by
    by_cases hjm : j ≤ m
    · simpa [b, hjm] using h j hj hjm
    · simp [b, hjm]⟩
  rw [val_add, val_congr (b := b) fun j _ hj => by simp [b, show j ≤ m by omega]]
  exact gilbreath_of_wall (r := 0) hb k (Nat.zero_le k)

/-! ## Lists and the finite certificate -/

theorem length_diffRow (l : List ℕ) : (diffRow l).length = l.length - 1 := by
  simp [diffRow]

theorem length_row (l : List ℕ) (i : ℕ) : (row l i).length = l.length - i := by
  induction i with
  | zero => simp [row]
  | succ i ih => simp [row, length_diffRow, ih]; omega

theorem getElem?_diffRow {l : List ℕ} {b : ℕ → ℕ}
    (h : ∀ j, j < l.length → l[j]? = some (b j)) :
    ∀ j, j < (diffRow l).length → (diffRow l)[j]? = some (step b j) := by
  intro j hj
  rw [length_diffRow] at hj
  simp [diffRow, List.getElem?_zipWith, h j (by omega), h (j + 1) (by omega), step]

/-- The list triangle agrees with the sequence triangle wherever the list reaches. -/
theorem row_eq_val (l : List ℕ) (i j : ℕ) (hj : j < l.length - i) :
    (row l i)[j]? = some (val (fun n => l.getD n 0) i j) := by
  induction i generalizing j with
  | zero =>
    simp only [row, val_zero]
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega)]
  | succ i ih =>
    refine getElem?_diffRow (fun k hk => ih k ?_) j ?_
    · rwa [length_row] at hk
    · rw [length_diffRow, length_row]; omega

theorem row_succ' (l : List ℕ) (i : ℕ) : row l (i + 1) = row (diffRow l) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [row] at ih ⊢; rw [ih]

theorem wallCertificateFrom_sound {l : List ℕ} {k : ℕ} (h : wallCertificateFrom l k = true) :
    (∀ i, i < k → leadsWithOne (row l i) = true) ∧ isWall (row l k) = true := by
  induction k generalizing l with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
  | succ k ih =>
    simp only [wallCertificateFrom, Bool.and_eq_true] at h
    obtain ⟨hl, ih⟩ := ih h.2
    refine ⟨fun i hi => ?_, by rwa [row_succ']⟩
    rcases i with _ | i
    · exact h.1
    · rw [row_succ']; exact hl i (by omega)

theorem isWall_eq_true {r : List ℕ} (h : isWall r = true) :
    ∃ t, r = 1 :: t ∧ ∀ x ∈ t, x = 0 ∨ x = 2 := by
  match r, h with
  | 1 :: t, h =>
    simp only [isWall, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨t, rfl, h⟩

/-- A computed wall certificate at depth {lit}`r` gives the head 1 in every row
of the finite triangle over {lit}`l`, not only the first {lit}`r`. -/
theorem wallCertificate_sound {l : List ℕ} {r : ℕ} (h : wallCertificate l r = true) :
    ∀ i, 1 ≤ i → i < l.length → val (fun n => l.getD n 0) i 0 = 1 := by
  simp only [wallCertificate, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hr, h⟩ := h
  obtain ⟨hlead, hwall⟩ := wallCertificateFrom_sound h
  rw [← row_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hr)] at hwall
  obtain ⟨t, ht, ht02⟩ := isWall_eq_true hwall
  have hlen : (row l r).length = t.length + 1 := by simp [ht]
  rw [length_row] at hlen
  have hr0 : val (fun n => l.getD n 0) r 0 = 1 := by
    have := row_eq_val l r 0 (by omega)
    rw [ht] at this; simpa using this.symm
  intro i hi hil
  by_cases hir : r ≤ i
  · refine wall_prefix (m := t.length) hr0 (fun j hj hjm => ?_) i hir (by omega)
    have := row_eq_val l r j (by omega)
    rw [ht] at this
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp only [List.getElem?_cons_succ] at this
    exact ht02 _ (List.mem_of_getElem? this)
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hl := hlead i' (by omega)
    rw [← row_succ'] at hl
    simp only [leadsWithOne, beq_iff_eq] at hl
    have := row_eq_val l (i' + 1) 0 (by omega)
    rw [← List.head?_eq_getElem?, hl] at this
    simpa using this.symm

end Tessella.Proofs.Gilbreath
