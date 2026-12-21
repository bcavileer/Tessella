module

public import Tessella.Proofs.Dynamics.Sierpinski

/-!
# One large entry: a Pascal skeleton and a small part

Put a single large value {lit}`V` at column {lit}`s` of an arbitrary first row {lit}`β`.
As long as {lit}`V` is large enough, the triangle splits exactly: where Pascal's triangle
mod 2 over a 1 at column {lit}`s` (the Sierpinski pattern of {lit}`single s`) has a 1, the
entry is {lit}`V` minus a small part, and everywhere else it is the small part itself. The
small part follows its own rule, which does not involve {lit}`V`: the absolute difference when
the two entries above lie on the same side of the skeleton, their sum when they lie on
different sides. The reason is that {lit}`|x - y|` is unchanged when both {lit}`x` and
{lit}`y` are replaced by {lit}`V - x` and {lit}`V - y`.

Read at column 0, this says the large value returns to the left edge exactly at the depths
{lit}`t` with {lit}`C(t, s)` odd, carrying {lit}`V` minus the small part there. So one large
entry causes an entry of at least 2 at column 0 at every such depth where the small part is at
most {lit}`V - 2`, for instance at depth {lit}`s + 2^L` when {lit}`s < 2^L`. In random dense
models the small part at those depths grows roughly like half the depth, which gives the
trains of delayed failures seen in the simulations.

At each power of two {lit}`2^m > s` the row is again one spike over a background, so the small
part restarts there ({lit}`smallPart_restart`).
-/

@[expose] public section

namespace Tessella.Dynamics.Gilbreath

open Tessella.Exact.Gilbreath Tessella.Proofs.Gilbreath

/-- The row {lit}`β` with the entry at column {lit}`s` replaced by {lit}`V`. -/
def spike (β : ℕ → ℕ) (s V : ℕ) : ℕ → ℕ := fun j => if j = s then V else β j

/-- The small part of the triangle over {lit}`spike β s V`. It starts from {lit}`β` with a 0 at
column {lit}`s`; below, it takes the absolute difference of the two entries above when they lie
on the same side of the Pascal skeleton {lit}`val (single s)`, and their sum otherwise. -/
def smallPart (β : ℕ → ℕ) (s : ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j = s then 0 else β j
  | i + 1, j =>
    if val (single s) i j = val (single s) i (j + 1) then
      absDiff (smallPart β s i j) (smallPart β s i (j + 1))
    else smallPart β s i j + smallPart β s i (j + 1)

private theorem absDiff_comp {V x y : ℕ} (hx : x ≤ V) (hy : y ≤ V) :
    absDiff (V - x) (V - y) = absDiff x y := by
  unfold absDiff; split_ifs <;> omega

/-- The split. If the small part stays at most {lit}`V` down to depth {lit}`n`, then down to that
depth every entry of the triangle over {lit}`spike β s V` is {lit}`V` minus the small part on the
Pascal skeleton and the small part off it. -/
theorem val_spike (β : ℕ → ℕ) (s V n : ℕ) (hV : ∀ i ≤ n, ∀ j, smallPart β s i j ≤ V) :
    ∀ i ≤ n, ∀ j, val (spike β s V) i j =
      if val (single s) i j = 1 then V - smallPart β s i j else smallPart β s i j := by
  intro i
  induction i with
  | zero =>
    intro _ j
    by_cases h : j = s
    · subst h; simp [spike, single, smallPart]
    · simp [spike, single, smallPart, h]
  | succ i ih =>
    intro hi j
    have h1 := ih (by omega) j
    have h2 := ih (by omega) (j + 1)
    have hp1 := val_single_le_one s i j
    have hp2 := val_single_le_one s i (j + 1)
    have hF1 := hV i (by omega) j
    have hF2 := hV i (by omega) (j + 1)
    have hF := hV (i + 1) hi j
    simp only [val_succ, smallPart] at hF ⊢
    rw [h1, h2]
    have e1 : val (single s) i j = 0 ∨ val (single s) i j = 1 := by omega
    have e2 : val (single s) i (j + 1) = 0 ∨ val (single s) i (j + 1) = 1 := by omega
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> simp only [e1, e2] at hF ⊢
    · simp [absDiff]
    · simp [absDiff] at hF ⊢; split_ifs <;> omega
    · simp [absDiff] at hF ⊢; split_ifs <;> omega
    · rw [ite_eq_left trivial, ite_eq_left trivial, absDiff_comp hF1 hF2]; simp [absDiff]

/-- At column 0, on the skeleton: the large value returns to the left edge at depth {lit}`t`
whenever {lit}`s ≤ t` and the binary digits of {lit}`s` are among those of {lit}`t`, and there the
entry is {lit}`V` minus the small part. -/
theorem val_spike_edge (β : ℕ → ℕ) (s V t : ℕ) (hV : ∀ i ≤ t, ∀ j, smallPart β s i j ≤ V)
    (hst : s ≤ t) (hbits : s &&& t = s) :
    val (spike β s V) t 0 = V - smallPart β s t 0 := by
  rw [val_spike β s V t hV t le_rfl 0]
  have : val (single s) t 0 = 1 := by
    rw [val_single_eq_one_iff]; simp; exact ⟨hst, hbits⟩
  simp [this]

/-- A delayed failure: if {lit}`s < 2^L`, the entry at depth {lit}`s + 2^L`, column 0 is at least
2 once {lit}`V` exceeds the small part there by 2 (and bounds it down to that depth). At that
depth the column-0 entry of the first row, {lit}`β (s + 2^L)`, plays no special role. -/
theorem spike_delayed_failure (β : ℕ → ℕ) (s V L : ℕ) (hs : s < 2 ^ L)
    (hV : ∀ i ≤ s + 2 ^ L, ∀ j, smallPart β s i j ≤ V)
    (hgap : smallPart β s (s + 2 ^ L) 0 + 2 ≤ V) :
    2 ≤ val (spike β s V) (s + 2 ^ L) 0 := by
  have hbits : s &&& (s + 2 ^ L) = s := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.add_comm]
    rcases Nat.lt_trichotomy k L with h | h | h
    · rw [Nat.testBit_two_pow_add_gt h]; simp
    · subst h; rw [Nat.testBit_lt_two_pow hs]; simp
    · have : s.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_trans hs (Nat.pow_lt_pow_right (by norm_num) h))
      simp [this]
  rw [val_spike_edge β s V _ hV (by omega) hbits]
  omega

/-- Row {lit}`2^m` of the triangle over a single 1 at column {lit}`s < 2^m` is that row again
(Lucas: {lit}`C(2^m, k)` is odd only for {lit}`k = 0` and {lit}`k = 2^m`). -/
theorem val_single_two_pow (s m : ℕ) (hs : s < 2 ^ m) : val (single s) (2 ^ m) = single s := by
  funext p
  have hle := val_single_le_one s (2 ^ m) p
  by_cases hp : p = s
  · subst hp
    have : val (single p) (2 ^ m) p = 1 := by
      rw [val_single_eq_one_iff]; simp
    simp [this, single]
  · have hne : val (single s) (2 ^ m) p ≠ 1 := by
      intro h
      obtain ⟨h1, -, h3⟩ := (val_single_eq_one_iff _ _ _).1 h
      have hlt : s - p < 2 ^ m := by omega
      have hz : (s - p) &&& 2 ^ m = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hk : m = k
        · subst hk; simp [Nat.testBit_lt_two_pow hlt]
        · simp [hk]
      omega
    simp [single, hp]; omega

/-- The restart. At a depth {lit}`2^m` beyond the spike ({lit}`s < 2^m`) the row is again one
spike over a background, so the small part starts afresh from that row's small part, with the
deficit accumulated at the spike, {lit}`smallPart β s (2^m) s`, added on the skeleton. Read
digit by digit, the small part at a depth {lit}`t` is a sum of such deficits over the binary
digits of {lit}`t` above {lit}`s`, each taken over a new background. -/
theorem smallPart_restart (β : ℕ → ℕ) (s m : ℕ) (hs : s < 2 ^ m) :
    ∀ i j, smallPart β s (2 ^ m + i) j =
      (if val (single s) i j = 1 then smallPart β s (2 ^ m) s else 0) +
        smallPart (smallPart β s (2 ^ m)) s i j := by
  have hsk : ∀ i j, val (single s) (2 ^ m + i) j = val (single s) i j := by
    intro i j; rw [val_add, val_single_two_pow s m hs]
  intro i
  induction i with
  | zero =>
    intro j
    by_cases h : j = s
    · subst h; simp [smallPart, single]
    · simp [smallPart, single, h]
  | succ i ih =>
    intro j
    rw [← Nat.add_assoc]
    simp only [smallPart]
    rw [hsk i j, hsk i (j + 1), ih j, ih (j + 1)]
    have hp1 := val_single_le_one s i j
    have hp2 := val_single_le_one s i (j + 1)
    have hnext : val (single s) (i + 1) j =
        absDiff (val (single s) i j) (val (single s) i (j + 1)) := val_succ _ _ _
    rw [hnext]
    have e1 : val (single s) i j = 0 ∨ val (single s) i j = 1 := by omega
    have e2 : val (single s) i (j + 1) = 0 ∨ val (single s) i (j + 1) = 1 := by omega
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> simp [e1, e2, absDiff] <;>
      first | omega | (split_ifs <;> omega)

end Tessella.Dynamics.Gilbreath
