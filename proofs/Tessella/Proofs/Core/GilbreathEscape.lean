module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Tactic

/-!
# The escape bound

The probability layer of Chase, Hunter and Tao's Theorem 1.2 (arXiv 2607.08712) rests on one
estimate about a single entry. The deterministic half is already in
{lit}`Tessella.Proofs.GilbreathTowers.pinned_of_large_bottom`: if the entries of the first row are
at most {lit}`D` and the bottom entry of the triangle over the first {lit}`n` of them is at least
2, then every index {lit}`m < n` is *pinned* — the values of {lit}`a m` that keep some entry of the
triangle in {lit}`{0, d}`, with every other entry fixed, contain no two consecutive integers.

So a failure forces each entry into a set with no two consecutive elements. This module bounds the
chance of that for one entry of the Cramér model, where entries are geometric: the
{lit}`2`-separation alone caps the probability at {lit}`1 / (2 - p)`, which is close to
{lit}`1 / 2` for the small {lit}`p` the model uses.

The bound is sharp: at {lit}`p = 1` the variable is 0 almost surely and {lit}`S = {0}` attains 1.
-/

@[expose] public section

namespace Tessella.Proofs.GilbreathEscape

open Finset

/-- A set of naturals with no two consecutive elements. This is the shape
{lit}`pinned_of_large_bottom` forces on the admissible values of a pinned entry. It is stated on
{lit}`Set ℕ` because that set of admissible values need not be finite. -/
def Separated (S : Set ℕ) : Prop := ∀ k ∈ S, k + 1 ∉ S

/-- Separation passes to subsets, which is what lets the finite bound give the general one. -/
theorem Separated.subset {S T : Set ℕ} (hS : Separated S) (h : T ⊆ S) : Separated T :=
  fun _ hk hk1 => hS _ (h hk) (h hk1)

/-- The geometric weight on {lit}`ℕ` with parameter {lit}`p`: {lit}`p * (1 - p)^k`. This is the
law of one entry in the Cramér model, where CHT take {lit}`p = 2 / (2 + log (n + 1))`. -/
noncomputable def geomPmf (p : ℝ) (k : ℕ) : ℝ := p * (1 - p) ^ k

theorem geomPmf_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) : 0 ≤ geomPmf p k := by
  unfold geomPmf
  have : (0:ℝ) ≤ 1 - p := by linarith
  positivity

theorem summable_geomPmf {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : Summable (geomPmf p) :=
  (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p

/-- The geometric weights sum to 1. -/
theorem tsum_geomPmf {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : ∑' k, geomPmf p k = 1 := by
  unfold geomPmf
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by linarith) (by linarith),
    show (1:ℝ) - (1 - p) = p by ring, mul_inv_cancel₀ (ne_of_gt hp0)]

/-- **The escape bound.** A set with no two consecutive elements carries geometric weight at most
{lit}`1 / (2 - p)`.

Pair each {lit}`k ∈ S` with {lit}`k + 1`. Separation makes the pairs disjoint, so the paired
weights still sum to at most 1; and the weight of {lit}`k + 1` is {lit}`(1 - p)` times that of
{lit}`k`, so the paired sum is {lit}`(2 - p)` times the sum over {lit}`S`. -/
theorem sum_geomPmf_le_of_separated {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {S : Finset ℕ} (hS : Separated (S : Set ℕ)) :
    ∑ k ∈ S, geomPmf p k ≤ 1 / (2 - p) := by
  unfold geomPmf
  set q : ℝ := 1 - p with hq
  have hq0 : 0 ≤ q := by simp only [hq]; linarith
  have hq1 : q < 1 := by simp only [hq]; linarith
  have hsummable : Summable (fun j : ℕ => p * q ^ j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left p
  -- The pairs `{k, k + 1}` for `k ∈ S` are disjoint.
  have hdisj : (S : Set ℕ).PairwiseDisjoint (fun k => ({k, k + 1} : Finset ℕ)) := by
    intro a ha b hb hab
    have ha' : a + 1 ∉ S := fun h => hS a ha (Finset.mem_coe.mpr h)
    have hb' : b + 1 ∉ S := fun h => hS b hb (Finset.mem_coe.mpr h)
    have haS : a ∈ S := Finset.mem_coe.mp ha
    have hbS : b ∈ S := Finset.mem_coe.mp hb
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl) (h | h)
    · exact hab h
    · exact hb' (by rw [← h]; exact haS)
    · exact ha' (by rw [h]; exact hbS)
    · exact hab (by omega)
  have hpair : ∀ k ∈ S, ∑ j ∈ ({k, k + 1} : Finset ℕ), p * q ^ j
      = p * q ^ k + p * q ^ (k + 1) := by
    intro k _
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  -- The paired weights sum to at most the whole geometric mass, which is 1.
  have hkey : ∑ k ∈ S, (p * q ^ k + p * q ^ (k + 1)) ≤ 1 := by
    rw [← Finset.sum_congr rfl hpair, ← Finset.sum_biUnion hdisj]
    calc ∑ j ∈ S.biUnion (fun k => ({k, k + 1} : Finset ℕ)), p * q ^ j
        ≤ ∑' j : ℕ, p * q ^ j := hsummable.sum_le_tsum _ (fun j _ => by positivity)
      _ = 1 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, hq,
            show (1:ℝ) - (1 - p) = p by ring, mul_inv_cancel₀ (ne_of_gt hp0)]
  have hfactor : ∑ k ∈ S, (p * q ^ k + p * q ^ (k + 1)) = (2 - p) * ∑ k ∈ S, p * q ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ, hq]; ring
  rw [hfactor] at hkey
  rw [le_div_iff₀ (by linarith)]
  linarith [hkey]

/-- **The escape bound, general form.** The same bound for an arbitrary separated set, finite or
not. The admissible values of a pinned entry are a set of naturals with no two consecutive
elements, with no reason to be finite, so this is the form the probability layer needs.

Every finite part of the set is itself separated, so the finite bound caps every partial sum, and
the sum is the supremum of those. -/
theorem tsum_geomPmf_le_of_separated {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {S : Set ℕ} (hS : Separated S) :
    ∑' k : S, geomPmf p k ≤ 1 / (2 - p) := by
  refine ((summable_geomPmf hp0 hp1).subtype (fun k => k ∈ S)).tsum_le_of_sum_le (fun T => ?_)
  simp only [Function.comp_apply]
  have hinj : ∀ a ∈ T, ∀ b ∈ T, (a : ℕ) = (b : ℕ) → a = b := fun a _ b _ h => Subtype.ext h
  rw [show ∑ i ∈ T, geomPmf p (i : ℕ) = ∑ k ∈ T.image (fun i : S => (i : ℕ)), geomPmf p k from
    (Finset.sum_image hinj).symm]
  refine sum_geomPmf_le_of_separated hp0 hp1 (hS.subset ?_)
  intro k hk
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hk
  obtain ⟨i, _, rfl⟩ := hk
  exact i.2

/-- The escape bound is a genuine saving whenever {lit}`p < 1`: the complement
{lit}`ε = (1 - p) / (2 - p)` is positive. This is the {lit}`1 - ε` of CHT's conditional escape
hypothesis. -/
theorem escape_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 1 / (2 - p) < 1 := by
  rw [div_lt_one (by linarith)]
  linarith

/-- For small {lit}`p` the bound is near {lit}`1 / 2`: it never exceeds {lit}`(1 + p) / 2` once
{lit}`p ≤ 1`. So the escape probability of {lit}`n` pinned entries is about {lit}`2^(-n)`, which
is what beats the tower count {lit}`2^D * (e * n / D + e)^(2 * D)` of
{lit}`Tessella.Proofs.GilbreathTowers.card_towers_le_real`. -/
theorem escape_le_half_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 / (2 - p) ≤ (1 + p) / 2 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith [sq_nonneg p]

end Tessella.Proofs.GilbreathEscape
