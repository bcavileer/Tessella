module

public import Tessella.Proofs.Core.Gilbreath

/-!
# Every sign pattern of a difference triangle occurs

A depth-{lit}`n` triangle over inputs {lit}`a 0, …, a n` makes {lit}`n(n+1)/2` comparisons:
row {lit}`k`, column {lit}`j` compares {lit}`val a k j` with {lit}`val a k (j + 1)` for
{lit}`k + j < n`. Fixing which side is larger at every comparison cuts the input
space into sign cones, the pieces on which the apex is one linear form. The exact
constants {lit}`c_i` are sums over these cones.

This file proves that every one of the {lit}`2^(n(n+1)/2)` patterns occurs, with
strict inequalities, so none of the cones is empty or lower-dimensional
(sampling and exhaustive counts through depth 6 had suggested this).

The witness is built from the right edge. With the signs fixed, each entry is the
entry to its right plus or minus the entry below it, so the whole triangle is a
linear function of its right edge. Putting {lit}`M^(n-k)` on row {lit}`k` of the right
edge, with {lit}`M = 2n + 1`, makes every entry of row {lit}`k` lie strictly within
{lit}`M^(n-k)` of {lit}`M^(n-k)`, hence positive, and then the differences are the
entries below with the chosen signs.
-/

@[expose] public section

namespace Tessella.Proofs.GilbreathSignPatterns

open Tessella.Exact.Gilbreath Tessella.Proofs.Gilbreath

/-- {lit}`+1` where the pattern says the left entry is larger, {lit}`-1` otherwise. -/
def sgn (σ : ℕ → ℕ → Bool) (k j : ℕ) : ℤ := if σ k j then 1 else -1

/-- The triangle built from the right edge. {lit}`edge σ n M r k` is the entry in row
{lit}`k` at distance {lit}`r` from the right end, column {lit}`n - k - r`. -/
def edge (σ : ℕ → ℕ → Bool) (n M : ℕ) : ℕ → ℕ → ℤ
  | 0, k => (M : ℤ) ^ (n - k)
  | r + 1, k => edge σ n M r k + sgn σ k (n - k - (r + 1)) * edge σ n M r (k + 1)

theorem abs_sgn (σ : ℕ → ℕ → Bool) (k j : ℕ) : |sgn σ k j| = 1 := by
  unfold sgn; split <;> simp

theorem edge_bound (σ : ℕ → ℕ → Bool) (n M : ℕ) (hM : 2 * n ≤ M) :
    ∀ r k, k + r ≤ n →
      |edge σ n M r k - (M : ℤ) ^ (n - k)| * M ≤ 2 * r * (M : ℤ) ^ (n - k) := by
  intro r
  induction r with
  | zero => intro k _; simp [edge]
  | succ r ih =>
    intro k hk
    have hP : (M : ℤ) ^ (n - k) = M * (M : ℤ) ^ (n - (k + 1)) := by
      rw [show n - k = n - (k + 1) + 1 by omega, pow_succ]; ring
    set P' := (M : ℤ) ^ (n - (k + 1))
    have hP'0 : 0 ≤ P' := by positivity
    have hM0 : (0 : ℤ) ≤ M := by positivity
    have h1 := ih k (by omega)
    have h2 := ih (k + 1) (by omega)
    -- the entry below is at most twice its edge value
    have hbelow : |edge σ n M r (k + 1)| ≤ 2 * P' := by
      have hr : (2 * r : ℤ) ≤ M := by exact_mod_cast (show 2 * r ≤ M by omega)
      have hd : |edge σ n M r (k + 1) - P'| * M ≤ P' * M := by
        calc _ ≤ 2 * r * P' := h2
          _ ≤ M * P' := by exact mul_le_mul_of_nonneg_right hr hP'0
          _ = P' * M := by ring
      have hd' : |edge σ n M r (k + 1) - P'| ≤ P' := by
        rcases Nat.eq_zero_or_pos M with hM' | hM'
        · subst hM'
          have : n = 0 := by omega
          omega
        · exact le_of_mul_le_mul_right hd (by exact_mod_cast hM')
      calc |edge σ n M r (k + 1)| = |(edge σ n M r (k + 1) - P') + P'| := by ring_nf
        _ ≤ |edge σ n M r (k + 1) - P'| + |P'| := abs_add_le _ _
        _ ≤ P' + P' := by rw [abs_of_nonneg hP'0]; linarith
        _ = 2 * P' := by ring
    have hstep : |edge σ n M (r + 1) k - (M : ℤ) ^ (n - k)|
        ≤ |edge σ n M r k - (M : ℤ) ^ (n - k)| + |edge σ n M r (k + 1)| := by
      rw [edge]
      calc _ = |(edge σ n M r k - (M : ℤ) ^ (n - k))
              + sgn σ k (n - k - (r + 1)) * edge σ n M r (k + 1)| := by ring_nf
        _ ≤ |edge σ n M r k - (M : ℤ) ^ (n - k)|
              + |sgn σ k (n - k - (r + 1)) * edge σ n M r (k + 1)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_sgn, one_mul]
    calc |edge σ n M (r + 1) k - (M : ℤ) ^ (n - k)| * M
        ≤ (|edge σ n M r k - (M : ℤ) ^ (n - k)| + |edge σ n M r (k + 1)|) * M :=
          mul_le_mul_of_nonneg_right hstep hM0
      _ = |edge σ n M r k - (M : ℤ) ^ (n - k)| * M + |edge σ n M r (k + 1)| * M := by ring
      _ ≤ 2 * r * (M : ℤ) ^ (n - k) + 2 * P' * M :=
          add_le_add h1 (mul_le_mul_of_nonneg_right hbelow hM0)
      _ = 2 * ((r + 1 : ℕ) : ℤ) * (M : ℤ) ^ (n - k) := by rw [hP]; push_cast; ring

theorem edge_pos (σ : ℕ → ℕ → Bool) (n : ℕ) :
    ∀ r k, k + r ≤ n → 0 < edge σ n (2 * n + 1) r k := by
  intro r k hk
  have hb := edge_bound σ n (2 * n + 1) (by omega) r k hk
  set P := ((2 * n + 1 : ℕ) : ℤ) ^ (n - k)
  have hP : 0 < P := by positivity
  have hlt : (2 * r : ℤ) < ((2 * n + 1 : ℕ) : ℤ) := by push_cast; omega
  have hd : |edge σ n (2 * n + 1) r k - P| < P := by
    have h : |edge σ n (2 * n + 1) r k - P| * ((2 * n + 1 : ℕ) : ℤ)
        < P * ((2 * n + 1 : ℕ) : ℤ) := by
      calc _ ≤ 2 * r * P := hb
        _ < ((2 * n + 1 : ℕ) : ℤ) * P := mul_lt_mul_of_pos_right hlt hP
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right h (by positivity)
  have := neg_abs_le (edge σ n (2 * n + 1) r k - P)
  linarith

/-- The inputs: the bottom-left-to-top row of the built triangle. -/
def witness (σ : ℕ → ℕ → Bool) (n : ℕ) (j : ℕ) : ℕ :=
  (edge σ n (2 * n + 1) (n - j) 0).toNat

/-- The sequence triangle over the witness is the built triangle. -/
theorem val_witness (σ : ℕ → ℕ → Bool) (n : ℕ) :
    ∀ k j, k + j ≤ n → (val (witness σ n) k j : ℤ) = edge σ n (2 * n + 1) (n - k - j) k := by
  intro k
  induction k with
  | zero =>
    intro j hj
    simp only [val_zero, witness, Nat.sub_zero]
    exact Int.toNat_of_nonneg (edge_pos σ n _ 0 (by omega)).le
  | succ k ih =>
    intro j hj
    have hl := ih j (by omega)
    have hr := ih (j + 1) (by omega)
    set r := n - (k + 1) - j
    have hsplit : n - k - j = r + 1 := by omega
    have hsplit' : n - k - (j + 1) = r := by omega
    rw [hsplit] at hl
    rw [hsplit'] at hr
    have hcol : n - k - (r + 1) = j := by omega
    have hbelow := edge_pos σ n r (k + 1) (by omega)
    rw [val_succ]
    rw [edge, hcol] at hl
    unfold absDiff
    unfold sgn at hl
    split_ifs at hl with hσ <;> split_ifs with hle <;> push_cast [hle] <;> omega

/-- Every sign pattern occurs, with strict inequalities. -/
theorem every_sign_pattern_occurs (n : ℕ) (σ : ℕ → ℕ → Bool) :
    ∃ a : ℕ → ℕ, ∀ k j, k + j < n →
      (σ k j = true → val a k (j + 1) < val a k j) ∧
      (σ k j = false → val a k j < val a k (j + 1)) := by
  refine ⟨witness σ n, fun k j hkj => ?_⟩
  have hl := val_witness σ n k j (by omega)
  have hr := val_witness σ n k (j + 1) (by omega)
  set r := n - (k + 1) - j
  rw [show n - k - j = r + 1 by omega, edge, show n - k - (r + 1) = j by omega] at hl
  rw [show n - k - (j + 1) = r by omega] at hr
  have hbelow := edge_pos σ n r (k + 1) (by omega)
  unfold sgn at hl
  constructor
  · intro h; rw [h] at hl; simp at hl; omega
  · intro h; rw [h] at hl; simp at hl; omega

end Tessella.Proofs.GilbreathSignPatterns
