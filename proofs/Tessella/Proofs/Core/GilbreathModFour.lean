module

public import Tessella.Proofs.Core.GilbreathCriterion

/-!
# The halved-gap triangle is the mod-4 word's triangle

Past the collapse row every entry of the Gilbreath triangle equals its parity, and by
{lit}`val_mod_two` the parity triangle over the halved gaps is the triangle over those gaps mod 2.
This module identifies that sequence with the residues of the primes mod 4.

Write {lit}`c n = 1` when the {lit}`(n+1)`-st prime is {lit}`3 mod 4` and {lit}`0` when it is
{lit}`1 mod 4` ({lit}`primeClassMod4`). A halved gap {lit}`(p (n+2) - p (n+1)) / 2` is odd exactly
when those two primes lie in different classes mod 4, so row 0 mod 2 is
{lit}`c n ⊕ c (n + 1)` — one difference step applied to {lit}`c`. Hence

* {lit}`halfGap_parity`: {lit}`val halfGap i j ≡ val primeClassMod4 (i + 1) j (mod 2)`.

The parity triangle over the halved gaps *is* the exclusive-or triangle over the primes mod 4,
shifted down one row. Combined with {lit}`Tessella.Proofs.Dynamics.parity_val` (mod 2 the entry at
row {lit}`i`, column {lit}`j` is {lit}`Σ_k C(i, k) · x (j + k)`) and Lucas at 2
({lit}`Nat.choose_mod_two_eq_one_iff`, {lit}`C(i, k)` odd exactly when the binary digits of
{lit}`k` lie among those of {lit}`i`), row {lit}`i` of the halved-gap triangle is

  {lit}`⊕` over {lit}`k` with binary digits inside those of {lit}`i + 1`, of {lit}`c (j + k)`.

So row {lit}`i` is a correlation of order {lit}`2 ^ (i + 1).popCount` in the mod-4 word. The rows
{lit}`i + 1 = 2 ^ m` are the cheapest: there the mask is {lit}`{0, 2 ^ m}` and the entry is the
two-point correlation {lit}`c j ⊕ c (j + 2 ^ m)`, so a zero run of length {lit}`L` there says that
{lit}`p j` and {lit}`p (j + 2 ^ m)` agree mod 4 for {lit}`L` consecutive {lit}`j`.

This grading by {lit}`popCount` is the point: the band is not uniformly hard, and only its
low-order rows are within reach of any statement about prime patterns.
-/

@[expose] public section

namespace Tessella.Proofs.GilbreathModFour

open Tessella.Exact.Gilbreath Tessella.Proofs.Gilbreath Tessella.Proofs.GilbreathTowers

/-- The mod-4 word of the odd primes: {lit}`1` at {lit}`n` when the {lit}`(n+1)`-st prime is
{lit}`3 mod 4`, {lit}`0` when it is {lit}`1 mod 4`. Indexed so that {lit}`primeClassMod4 n` and
{lit}`primeClassMod4 (n + 1)` are the two primes of {lit}`halfGap n`. -/
noncomputable def primeClassMod4 (n : ℕ) : ℕ :=
  if Nat.nth Nat.Prime (n + 1) % 4 = 3 then 1 else 0

theorem primeClassMod4_le_one (n : ℕ) : primeClassMod4 n ≤ 1 := by
  unfold primeClassMod4; split <;> omega

/-- Every prime after the first is odd. -/
theorem nth_prime_succ_odd (n : ℕ) : Nat.nth Nat.Prime (n + 1) % 2 = 1 := by
  have hodd : Odd (Nat.nth Nat.Prime (n + 1)) := by
    refine (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n + 1)).odd_of_ne_two ?_
    have := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < n + 1 by omega)
    rw [Nat.nth_prime_zero_eq_two] at this
    omega
  exact Nat.odd_iff.mp hodd

/-- A halved gap is odd exactly when its two primes lie in different classes mod 4. -/
theorem halfGap_mod_two (n : ℕ) :
    halfGap n % 2 = (primeClassMod4 n + primeClassMod4 (n + 1)) % 2 := by
  have ha : Nat.nth Nat.Prime (n + 1) % 2 = 1 := nth_prime_succ_odd n
  have hb : Nat.nth Nat.Prime (n + 2) % 2 = 1 := nth_prime_succ_odd (n + 1)
  have hab : Nat.nth Nat.Prime (n + 1) < Nat.nth Nat.Prime (n + 2) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hc1 : primeClassMod4 n
      = if Nat.nth Nat.Prime (n + 1) % 4 = 3 then 1 else 0 := rfl
  have hc2 : primeClassMod4 (n + 1)
      = if Nat.nth Nat.Prime (n + 2) % 4 = 3 then 1 else 0 := rfl
  have hg : halfGap n
      = (Nat.nth Nat.Prime (n + 2) - Nat.nth Nat.Prime (n + 1)) / 2 := rfl
  rw [hc1, hc2, hg]
  split_ifs <;> omega

/-- **The halved-gap parity triangle is the mod-4 word's exclusive-or triangle, shifted one row.**
-/
theorem halfGap_parity (i j : ℕ) :
    val halfGap i j % 2 = val primeClassMod4 (i + 1) j % 2 := by
  have hstep : (fun n => halfGap n % 2) = val (fun n => primeClassMod4 n % 2) 1 := by
    funext n
    have h1 := halfGap_mod_two n
    have h2 := primeClassMod4_le_one n
    have h3 := primeClassMod4_le_one (n + 1)
    show halfGap n % 2 = absDiff (primeClassMod4 n % 2) (primeClassMod4 (n + 1) % 2)
    unfold absDiff
    split <;> omega
  rw [val_mod_two halfGap i j, hstep, ← val_add, val_mod_two primeClassMod4 (i + 1) j,
    Nat.add_comm 1 i]

/-! ## The two-point rows

At a height one less than a power of two the mask is just the two ends, so the entry is a
two-point correlation. Rather than go through Lucas, this follows from a doubling identity for the
parity triangle over any sequence: applying {lit}`2 ^ m` steps twice, the two middle terms repeat
and cancel mod 2. -/

/-- **Doubling.** Mod 2, {lit}`2 ^ m` difference steps leave {lit}`a j + a (j + 2 ^ m)`. The
sequence is arbitrary, so the induction can apply the statement to {lit}`val a (2 ^ m)`. -/
theorem val_pow_two_mod_two : ∀ (m : ℕ) (a : ℕ → ℕ) (j : ℕ),
    val a (2 ^ m) j % 2 = (a j + a (j + 2 ^ m)) % 2 := by
  intro m
  induction m with
  | zero =>
    intro a j
    show val a 1 j % 2 = (a j + a (j + 1)) % 2
    rw [val_succ, val_zero]
    unfold absDiff
    split <;> omega
  | succ m ih =>
    intro a j
    have hpow : (2:ℕ) ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rw [hpow, val_add]
    have h1 := ih (val a (2 ^ m)) j
    have h2 := ih a j
    have h3 := ih a (j + 2 ^ m)
    rw [show j + 2 ^ m + 2 ^ m = j + (2 ^ m + 2 ^ m) by ring] at h3
    omega

/-- **The two-point rows.** At height {lit}`2 ^ m - 1` the entry is
{lit}`c j ⊕ c (j + 2 ^ m)`: a zero there says the primes at index distance {lit}`2 ^ m` agree
mod 4. So a zero run of length {lit}`L` in that row is a statement about *pairs* of primes, not
about {lit}`W` consecutive ones — these are the cheapest rows of the band, and the only ones a
prime-pattern conjecture could reach. -/
theorem halfGap_parity_two_point (m j : ℕ) :
    val halfGap (2 ^ m - 1) j % 2
      = (primeClassMod4 j + primeClassMod4 (j + 2 ^ m)) % 2 := by
  have hpos : 1 ≤ (2:ℕ) ^ m := Nat.one_le_two_pow
  rw [halfGap_parity, show 2 ^ m - 1 + 1 = 2 ^ m by omega]
  exact val_pow_two_mod_two m primeClassMod4 j

/-- The head of row {lit}`i` over the halved gaps has the parity of the mod-4 word's row
{lit}`i + 1`. Gilbreath's property asks for head 1; this says exactly when the head is odd, which
by {lit}`primes_val_parity` it always is, so the content of the conjecture is the upper bound, not
the parity. -/
theorem halfGap_head_parity (i : ℕ) :
    val halfGap i 0 % 2 = val primeClassMod4 (i + 1) 0 % 2 :=
  halfGap_parity i 0

end Tessella.Proofs.GilbreathModFour
