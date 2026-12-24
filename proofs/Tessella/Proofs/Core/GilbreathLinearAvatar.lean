module

public import Tessella.Proofs.Core.GilbreathCriterion

/-!
# Linear weights see no more than parity

{lit}`cellwise_avatar_eq_parity` rules out every *cellwise* avatar of the difference step: a map
{lit}`f` on single entries with {lit}`f (absDiff x y) = f x / f y` must be the parity character.
Its docstring goes on to say that this is "why the only linear avatar of the triangle is mod 2",
but the theorem does not establish that. A linear functional of a whole row,
{lit}`∑ i, c i * x i`, is not a cellwise map, and nothing above excludes one.

This module closes that gap for linear weights, and states plainly what it still leaves open.

The obstruction is the sign, and one pair of instances exposes it. Residues cannot tell
{lit}`absDiff 0 1 = 1` from {lit}`absDiff m 1 = m - 1`, because {lit}`0` and {lit}`m` agree mod
{lit}`m`, yet the two values are {lit}`1` and {lit}`-1`. A weight whose contribution depends only
on the residues of the inputs must therefore satisfy {lit}`c = -c`.

* {lit}`linear_avatar_two_torsion`: such a weight is 2-torsion.
* {lit}`two_torsion_factors_parity`: a 2-torsion weight cannot separate two values of equal parity.
* {lit}`two_torsion_odd_eq_zero`: with an odd modulus it is zero outright.
* {lit}`linear_avatar_eq_parity`: the two consequences together.

So the linear route is closed as well, not merely the cellwise one, and for an odd modulus it is
empty rather than coarse. **What remains open is the non-linear case.** A global functional of a
row that is not a linear form — the alternating sums that decide invertibility for the linear
cyclic Ducci map are of this shape — is excluded by neither theorem.
-/

open Tessella.Exact.Gilbreath

namespace Tessella.Proofs.GilbreathLinearAvatar

/-- A weight whose linear contribution to a difference step is determined by the residues of the
two inputs is 2-torsion: residues cannot separate {lit}`absDiff 0 1 = 1` from
{lit}`absDiff m 1 = m - 1`, so {lit}`c * 1 = c * (-1)`. -/
theorem linear_avatar_two_torsion {m : ℕ} (hm : 1 < m) (c : ZMod m)
    (hc : ∀ a b a' b' : ℕ, (a : ZMod m) = (a' : ZMod m) → (b : ZMod m) = (b' : ZMod m) →
      c * (absDiff a b : ZMod m) = c * (absDiff a' b' : ZMod m)) :
    2 * c = 0 := by
  have hm0 : (m : ZMod m) = 0 := ZMod.natCast_self m
  have hpred : ((m - 1 : ℕ) : ZMod m) = -1 := by
    have hsum : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
      have hcast : ((m - 1 : ℕ) : ZMod m) + ((1 : ℕ) : ZMod m) = ((m - 1 + 1 : ℕ) : ZMod m) := by
        push_cast; ring
      rw [Nat.sub_add_cancel (by omega)] at hcast
      simpa [hm0] using hcast
    linear_combination hsum
  have h := hc 0 1 m 1 (by simp) rfl
  rw [show absDiff 0 1 = 1 by unfold absDiff; split <;> omega,
      show absDiff m 1 = m - 1 by unfold absDiff; split <;> omega] at h
  rw [hpred] at h
  push_cast at h
  linear_combination h

/-- A 2-torsion weight cannot distinguish two values of the same parity. -/
theorem two_torsion_factors_parity {m : ℕ} (c : ZMod m) (h2 : 2 * c = 0)
    (a b : ℕ) (hab : a % 2 = b % 2) : c * (a : ZMod m) = c * (b : ZMod m) := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨k, hk⟩ : ∃ k, b = a + 2 * k := ⟨(b - a) / 2, by omega⟩
    subst hk; push_cast
    linear_combination (-(k : ZMod m)) * h2
  · obtain ⟨k, hk⟩ : ∃ k, a = b + 2 * k := ⟨(a - b) / 2, by omega⟩
    subst hk; push_cast
    linear_combination (k : ZMod m) * h2

/-- With an odd modulus, 2 is invertible, so a 2-torsion weight vanishes. -/
theorem two_torsion_odd_eq_zero {m : ℕ} (hodd : Odd m) (c : ZMod m) (h2 : 2 * c = 0) : c = 0 := by
  have hm1 : m % 2 = 1 := Nat.odd_iff.mp hodd
  obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
  have h0 : ((2 * t + 1 : ℕ) : ZMod m) = 0 := by rw [← ht]; exact ZMod.natCast_self m
  push_cast at h0
  linear_combination (-(t : ZMod m)) * h2 + c * h0

/-- **A linear weight sees no more than parity.** If a weight's contribution to a difference step
is determined by the residues of the inputs, then it cannot separate values of equal parity, and
with an odd modulus it is zero. This extends {lit}`cellwise_avatar_eq_parity` from cellwise maps
to linear forms; non-linear functionals of a row remain unaddressed. -/
theorem linear_avatar_eq_parity {m : ℕ} (hm : 1 < m) (c : ZMod m)
    (hc : ∀ a b a' b' : ℕ, (a : ZMod m) = (a' : ZMod m) → (b : ZMod m) = (b' : ZMod m) →
      c * (absDiff a b : ZMod m) = c * (absDiff a' b' : ZMod m)) :
    (∀ u v : ℕ, u % 2 = v % 2 → c * (u : ZMod m) = c * (v : ZMod m)) ∧ (Odd m → c = 0) :=
  have h2 := linear_avatar_two_torsion hm c hc
  ⟨two_torsion_factors_parity c h2, fun hodd => two_torsion_odd_eq_zero hodd c h2⟩

end Tessella.Proofs.GilbreathLinearAvatar
