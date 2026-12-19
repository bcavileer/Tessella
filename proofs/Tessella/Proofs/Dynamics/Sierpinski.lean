module

public import Tessella.Proofs.Dynamics.Gilbreath
public import Mathlib.Data.Nat.Choose.Lucas

/-!
# The triangle over a single 1

Start the Gilbreath map from a row with one 1 at column {lit}`q` and 0 elsewhere.
Every entry stays in {lit}`{0, 1}`, where the map is rule 102, and the triangle is
Pascal's triangle mod 2 read from the right: the entry at depth {lit}`t`, column
{lit}`p` is {lit}`C(t, q - p) mod 2`. By Lucas's theorem that is 1 exactly when the
binary digits of {lit}`q - p` are among those of {lit}`t`, which is the Sierpinski
pattern.
-/

@[expose] public section

namespace Tessella.Dynamics.Gilbreath

open Tessella.Exact.Gilbreath Tessella.Proofs.Gilbreath

private theorem bits_aux (a b c e : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2) (he : e < 2)
    (hand : e = 1 ↔ a = 1 ∧ b = 1) :
    (b.choose a % 2 * c) % 2 = 1 ↔ e = a ∧ c = 1 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases e <;> simp_all

/-- Lucas's theorem at {lit}`p = 2`: {lit}`C(n, k)` is odd exactly when every binary
digit of {lit}`k` is a digit of {lit}`n`. -/
theorem choose_mod_two_eq_one_iff (n k : ℕ) : n.choose k % 2 = 1 ↔ k &&& n = k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp [Nat.choose_eq_zero_of_lt hk]; omega
    have hl : n.choose k % 2 = ((n % 2).choose (k % 2) * (n / 2).choose (k / 2)) % 2 :=
      @Choose.choose_modEq_choose_mod_mul_choose_div_nat n k 2 ⟨Nat.prime_two⟩
    have ihk := ih (n / 2) (by omega) (k / 2)
    have hsplit : ∀ x y : ℕ, x = y ↔ x % 2 = y % 2 ∧ x / 2 = y / 2 := fun x y =>
      ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by omega⟩
    rw [hl, Nat.mul_mod, hsplit (k &&& n) k, Nat.and_div_two, ← ihk]
    exact bits_aux (k % 2) (n % 2) _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) Nat.and_mod_two_eq_one

/-- The row with a single 1 at column {lit}`q`. -/
def single (q : ℕ) : ℕ → ℕ := fun j => if j = q then 1 else 0

theorem val_single_le_one (q t p : ℕ) : val (single q) t p ≤ 1 :=
  val_le (fun j => by unfold single; split <;> omega) t p

/-- Mod 2, the triangle over a single 1 is Pascal's triangle. -/
theorem val_single_cast (q t p : ℕ) :
    ((val (single q) t p : ℕ) : ZMod 2) =
      if p ≤ q ∧ q ≤ p + t then ((t.choose (q - p) : ℕ) : ZMod 2) else 0 := by
  rw [parity_val]
  split_ifs with h
  · rw [Finset.sum_eq_single (q - p)]
    · simp [single, show p + (q - p) = q by omega]
    · intro k _ hk; simp [single, show p + k ≠ q by omega]
    · intro hk; simp at hk; omega
  · refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_range] at hk
    simp [single, show p + k ≠ q by omega]

/-- The Sierpinski pattern: the entry at depth {lit}`t`, column {lit}`p` of the triangle
over a single 1 at column {lit}`q` is 1 exactly when {lit}`p ≤ q ≤ p + t` and the binary
digits of {lit}`q - p` are among those of {lit}`t`; otherwise it is 0. -/
theorem val_single_eq_one_iff (q t p : ℕ) :
    val (single q) t p = 1 ↔ p ≤ q ∧ q ≤ p + t ∧ (q - p) &&& t = q - p := by
  have hle := val_single_le_one q t p
  have hcast := val_single_cast q t p
  have key : val (single q) t p = 1 ↔ ((val (single q) t p : ℕ) : ZMod 2) = 1 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h
      rcases Nat.lt_or_ge (val (single q) t p) 1 with h0 | h1
      · rw [show val (single q) t p = 0 by omega] at h; exact absurd h (by decide)
      · omega
  have hz : ∀ m : ℕ, ((m : ZMod 2) = 1 ↔ m % 2 = 1) := by
    intro m
    rw [← ZMod.natCast_mod m 2]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] <;> decide
  rw [key, hcast]
  split_ifs with h
  · rw [hz, choose_mod_two_eq_one_iff]
    tauto
  · simp only [zero_ne_one, false_iff]; tauto

end Tessella.Dynamics.Gilbreath
