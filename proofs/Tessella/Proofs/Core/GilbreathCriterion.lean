module

public import Tessella.Proofs.Core.GilbreathTowers
public import Tessella.Proofs.Core.GilbreathCHT

/-!
# The deterministic criterion

Chase, Hunter and Tao's Theorem 1.6 (arXiv 2607.08712): if the first {lit}`N` entries are at
most {lit}`2^M`, no row holds {lit}`L` zeros in a row, and the right part of the triangle holds
no long shallow block valued in {lit}`{0, d}`, then the bottom entry {lit}`val e (N - 1) 0` is
0 or 1. The proof follows their §5: coarse monotonicity (Lemmas 5.1 and 5.2), a large triangle
(Proposition 5.3), good blocks (Definition 5.4, Lemma 5.5), strict monotonicity (Lemma 5.7),
small or huge good blocks (Lemma 5.8), and the tower pigeonhole.

The proofs follow Leonardo Arzeno's {lit}`gilbreath-lean4` (Apache-2.0, commit
{lit}`ea8d7fc686fe9b05ca010d889e6d2b2839fe427a`, file
{lit}`Gilbreath/CriterioDeterministico.lean`), restated on {lit}`val`. Arzeno repairs the gap
in the paper's proof of Lemma 5.7 by anchoring the block at {lit}`p`; the repair is kept.

Two changes from both sources. A sharper count in Lemma 5.8 lowers the constant in
{lit}`R 0 ≥ C * L * 8^M` from the paper's {lit}`100` (and guido-91's {lit}`17`) to {lit}`6`;
a smaller margin there ({lit}`goodBlock_small_or_huge_sharp`) cuts the scale-dependent windows
by about 8 more ({lit}`deterministic_criterion_sharp`).
And the reduction to the halved prime gaps (guido-91's {lit}`gilbreath_of_halfGaps`) is restated
on {lit}`val` as an equivalence: Gilbreath's conjecture holds exactly when every row of the
triangle over the halved gaps starts with 0 or 1.
-/

@[expose] public section

namespace Tessella.Proofs.GilbreathTowers

open Finset
open Tessella.Exact.Gilbreath Tessella.Proofs.Gilbreath

/-! ## Coarse monotonicity (CHT Lemmas 5.1 and 5.2) -/

/-- CHT Lemma 5.1, in doubled horizontal coordinates {lit}`2 * j + i` (no half units), inside an
ambient triangle with entries at most {lit}`D` and no block of {lit}`L` zeros. -/
theorem coarse_monotonicity_aux (e : ℕ → ℕ) (i_amb j_amb len_amb D L : ℕ) (hL : 1 ≤ L)
    (hle : ∀ i j, InTriangle i_amb j_amb len_amb i j → val e i j ≤ D)
    (hsem0 : ∀ i j, InTriangle i_amb j_amb len_amb i j →
      j + i + L ≤ j_amb + i_amb + len_amb → ∃ h < L, val e i (j + h) ≠ 0) :
    ∀ t, ∀ i j len d i' j',
      i = i_amb + t → 1 ≤ d → 1 ≤ len → len ≤ L →
      InTriangle i_amb j_amb len_amb i j →
      j + i + len ≤ j_amb + i_amb + len_amb →
      (∀ h < len, val e i (j + h) = 0 ∨ val e i (j + h) = d) →
      (∃ h < len, val e i (j + h) = d) →
      InTriangle i_amb j_amb len_amb i' j' → i' ≤ i →
      ∃ j'', InTriangle i_amb j_amb len_amb i' j'' ∧ d ≤ val e i' j'' ∧
        2 * absDiff j'' j' ≤
          (absDiff (2 * j' + i') (2 * j + i + (len - 1)) - (i - i') - (len - 1)) +
          (D - d + 1) * (2 * L + 1) := by
  intro t
  induction t with
  | zero =>
    intro i j len d i' j' hi hd hlen hlenL hntI hfit hzd ⟨h₀, hh₀, hd₀⟩ hnt' hi'
    obtain ⟨hnt1, hnt2, hnt3⟩ := hntI
    obtain ⟨hnt1', hnt2', hnt3'⟩ := hnt'
    have hii : i' = i := by omega
    subst hii
    have hdD : d ≤ D := by
      rw [← hd₀]
      exact hle _ _ ⟨hnt1, by omega, by omega⟩
    refine ⟨j + h₀, ⟨hnt1, by omega, by omega⟩, by omega, ?_⟩
    have hstep : 2 * absDiff (j + h₀) j' = absDiff (2 * j' + i') (2 * (j + h₀) + i') := by
      simp only [absDiff_eq]; omega
    have htri : absDiff (2 * j' + i') (2 * (j + h₀) + i') ≤
        absDiff (2 * j' + i') (2 * j + i' + (len - 1)) +
        absDiff (2 * j + i' + (len - 1)) (2 * (j + h₀) + i') := by
      simp only [absDiff_eq]; omega
    have hmid : absDiff (2 * j + i' + (len - 1)) (2 * (j + h₀) + i') ≤ len - 1 := by
      simp only [absDiff_eq]; omega
    have h1 : 1 ≤ D - d + 1 := by omega
    have hmul : 2 * L + 1 ≤ (D - d + 1) * (2 * L + 1) := Nat.le_mul_of_pos_left _ h1
    omega
  | succ t ih =>
    intro i j len d i' j' hi hd hlen hlenL hntI hfit hzd ⟨h₀, hh₀, hd₀⟩ hnt' hi'
    obtain ⟨hnt1, hnt2, hnt3⟩ := hntI
    obtain ⟨hnt1', hnt2', hnt3'⟩ := hnt'
    have hdD : d ≤ D := by
      rw [← hd₀]
      exact hle _ _ ⟨hnt1, by omega, by omega⟩
    by_cases heq_i : i' = i
    · subst heq_i
      refine ⟨j + h₀, ⟨hnt1, by omega, by omega⟩, by omega, ?_⟩
      have hstep : 2 * absDiff (j + h₀) j' = absDiff (2 * j' + i') (2 * (j + h₀) + i') := by
        simp only [absDiff_eq]; omega
      have htri : absDiff (2 * j' + i') (2 * (j + h₀) + i') ≤
          absDiff (2 * j' + i') (2 * j + i' + (len - 1)) +
          absDiff (2 * j + i' + (len - 1)) (2 * (j + h₀) + i') := by
        simp only [absDiff_eq]; omega
      have hmid : absDiff (2 * j + i' + (len - 1)) (2 * (j + h₀) + i') ≤ len - 1 := by
        simp only [absDiff_eq]; omega
      have h1 : 1 ≤ D - d + 1 := by omega
      have hmul : 2 * L + 1 ≤ (D - d + 1) * (2 * L + 1) := Nat.le_mul_of_pos_left _ h1
      omega
    · have hi'_lt : i' < i := by omega
      have hi1 : i = (i_amb + t) + 1 := by omega
      rw [hi1] at hzd hd₀
      rcases parentage_up e (i_amb + t) j len d hd hzd ⟨h₀, hh₀, hd₀⟩ with
          ⟨hzdP, hatP⟩ | ⟨h_star, hh_star, hd_star⟩
      · -- the parent `(i_amb + t, j) + [len + 1]` stays `{0, d}`-valued
        by_cases hlen_lt : len < L
        · obtain ⟨j'', hnt'', hd'', hdist⟩ :=
            ih (i_amb + t) j (len + 1) d i' j' rfl hd (by omega) (by omega)
              ⟨by omega, hnt2, by omega⟩ (by omega) hzdP hatP ⟨hnt1', hnt2', hnt3'⟩ (by omega)
          refine ⟨j'', hnt'', hd'', ?_⟩
          have hcenter : 2 * j + (i_amb + t) + (len + 1 - 1) = 2 * j + i + (len - 1) := by omega
          rw [hcenter] at hdist
          omega
        · -- `len = L`, so `len + 1 = L + 1`: take the length-`L` subblock nearest `p'`
          have hlen_eq : len = L := by omega
          have hL2 : 2 ≤ L := by
            by_contra hL1
            have hLeq : L = 1 := by omega
            have h0_ex : ∃ h < len + 1, val e (i_amb + t) (j + h) = 0 := by
              rcases parentage e (i_amb + t) j len d hd hzd ⟨h₀, hh₀, hd₀⟩ with
                  ⟨_, h0, _⟩ | ⟨a, ha0, _, _, _, ⟨h, hh, hval⟩⟩ | ⟨h, hh, h2d⟩
              · exact h0
              · exfalso
                rcases hzdP h hh with hz | hdd <;> omega
              · exfalso
                rcases hzdP h hh with hz | hdd <;> omega
            obtain ⟨hz, hhz, hval0⟩ := h0_ex
            obtain ⟨hx, hhx, hne⟩ := hsem0 (i_amb + t) (j + hz) ⟨by omega, by omega, by omega⟩ (by omega)
            have : hx = 0 := by omega
            subst this
            simp [hval0] at hne
          have hsubL : ∃ h < L, val e (i_amb + t) (j + h) = d := by
            obtain ⟨h, hh, hne⟩ := hsem0 (i_amb + t) j ⟨by omega, hnt2, by omega⟩ (by omega)
            rcases hzdP h (by omega) with hz | hdd
            · exact absurd hz hne
            · exact ⟨h, hh, hdd⟩
          have hsubR : ∃ h < L, val e (i_amb + t) (j + 1 + h) = d := by
            obtain ⟨h, hh, hne⟩ := hsem0 (i_amb + t) (j + 1) ⟨by omega, by omega, by omega⟩ (by omega)
            rcases hzdP (h + 1) (by omega) with hz | hdd
            · rw [show j + (h + 1) = j + 1 + h by omega] at hz
              exact absurd hz hne
            · rw [show j + (h + 1) = j + 1 + h by omega] at hdd
              exact ⟨h, hh, hdd⟩
          by_cases hside : 2 * j' + i' ≤ 2 * j + i + (len - 1)
          · -- take the left subblock `(i_amb + t, j) + [L]`
            obtain ⟨j'', hnt'', hd'', hdist⟩ :=
              ih (i_amb + t) j L d i' j' rfl hd (by omega) (le_refl L)
                ⟨by omega, hnt2, by omega⟩ (by omega)
                (fun h hh => hzdP h (by omega)) hsubL ⟨hnt1', hnt2', hnt3'⟩ (by omega)
            refine ⟨j'', hnt'', hd'', ?_⟩
            have hdif : absDiff (2 * j' + i') (2 * j + (i_amb + t) + (L - 1)) - (i_amb + t - i') - (L - 1) ≤
                absDiff (2 * j' + i') (2 * j + i + (len - 1)) - (i - i') - (len - 1) := by
              simp only [absDiff_eq]; omega
            omega
          · -- take the right subblock `(i_amb + t, j + 1) + [L]`
            obtain ⟨j'', hnt'', hd'', hdist⟩ :=
              ih (i_amb + t) (j + 1) L d i' j' rfl hd (by omega) (le_refl L)
                ⟨by omega, by omega, by omega⟩ (by omega)
                (fun h hh => by
                  have := hzdP (h + 1) (by omega)
                  rwa [show j + (h + 1) = j + 1 + h by omega] at this)
                hsubR ⟨hnt1', hnt2', hnt3'⟩ (by omega)
            refine ⟨j'', hnt'', hd'', ?_⟩
            have hdif : absDiff (2 * j' + i') (2 * (j + 1) + (i_amb + t) + (L - 1)) - (i_amb + t - i') - (L - 1) ≤
                absDiff (2 * j' + i') (2 * j + i + (len - 1)) - (i - i') - (len - 1) := by
              simp only [absDiff_eq]; omega
            omega
      · -- the parent attains `d' = val e (i_amb + t) (j + h_star) > d`
        set d' := val e (i_amb + t) (j + h_star)
        have hd'_le : d' ≤ D := hle _ _ ⟨by omega, by omega, by omega⟩
        obtain ⟨j'', hnt'', hd'', hdist⟩ :=
          ih (i_amb + t) (j + h_star) 1 d' i' j' rfl (by omega) (le_refl 1) hL
            ⟨by omega, by omega, by omega⟩ (by omega)
            (fun h hh => Or.inr (by rw [show h = 0 by omega, add_zero]))
            ⟨0, by omega, by rw [add_zero]⟩ ⟨hnt1', hnt2', hnt3'⟩ (by omega)
        refine ⟨j'', hnt'', by omega, ?_⟩
        have htri : absDiff (2 * j' + i') (2 * (j + h_star) + (i_amb + t) + (1 - 1)) ≤
            absDiff (2 * j' + i') (2 * j + i + (len - 1)) +
            absDiff (2 * j + i + (len - 1)) (2 * (j + h_star) + (i_amb + t)) := by
          simp only [absDiff_eq]; omega
        have hgap : absDiff (2 * j + i + (len - 1)) (2 * (j + h_star) + (i_amb + t)) ≤ len := by
          simp only [absDiff_eq]; omega
        have hdrop : (D - d' + 1) * (2 * L + 1) + (2 * L + 1) ≤ (D - d + 1) * (2 * L + 1) := by
          have : (D - d' + 1) + 1 ≤ D - d + 1 := by omega
          calc (D - d' + 1) * (2 * L + 1) + (2 * L + 1)
              = ((D - d' + 1) + 1) * (2 * L + 1) := by ring
            _ ≤ (D - d + 1) * (2 * L + 1) := Nat.mul_le_mul_right _ this
        omega

/-- CHT Lemma 5.2, coarse monotonicity: if {lit}`(ip, jp)` in the ambient triangle has value
{lit}`d ≥ 1` and {lit}`(i', j')` lies in its backward light cone, some {lit}`(i', j'')` in the
ambient triangle has value at least {lit}`d` and {lit}`2 * |j'' - j'| ≤ D * (2 * L + 1)`. -/
theorem coarse_monotonicity (e : ℕ → ℕ) (i_amb j_amb len_amb D L : ℕ) (hL : 1 ≤ L)
    (hle : ∀ i j, InTriangle i_amb j_amb len_amb i j → val e i j ≤ D)
    (hsem0 : ∀ i j, InTriangle i_amb j_amb len_amb i j →
      j + i + L ≤ j_amb + i_amb + len_amb → ∃ h < L, val e i (j + h) ≠ 0)
    (ip jp d i' j' : ℕ) (hd : 1 ≤ d)
    (hnt_p : InTriangle i_amb j_amb len_amb ip jp) (hval : val e ip jp = d)
    (hnt' : InTriangle i_amb j_amb len_amb i' j')
    (hcone1 : i' ≤ ip) (hcone2 : jp ≤ j') (hcone3 : j' + i' ≤ jp + ip) :
    ∃ j'', InTriangle i_amb j_amb len_amb i' j'' ∧ d ≤ val e i' j'' ∧
      2 * absDiff j'' j' ≤ D * (2 * L + 1) := by
  obtain ⟨j'', hnt'', hd'', hdist⟩ :=
    coarse_monotonicity_aux e i_amb j_amb len_amb D L hL hle hsem0 (ip - i_amb) ip jp 1 d i' j'
      (by have := hnt_p.1; omega) hd (le_refl 1) hL hnt_p (by have := hnt_p.2.2; omega)
      (fun h hh => Or.inr (by rw [show h = 0 by omega, add_zero]; exact hval))
      ⟨0, by omega, by rw [add_zero]; exact hval⟩ hnt' hcone1
  have hzero : absDiff (2 * j' + i') (2 * jp + ip + (1 - 1)) ≤ ip - i' := by
    simp only [absDiff_eq]; omega
  have hsub0 : absDiff (2 * j' + i') (2 * jp + ip + (1 - 1)) - (ip - i') - (1 - 1) = 0 := by omega
  rw [hsub0, zero_add] at hdist
  have hdD : d ≤ D := by rw [← hval]; exact hle _ _ hnt_p
  have hD : (D - d + 1) * (2 * L + 1) ≤ D * (2 * L + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact ⟨j'', hnt'', hd'', le_trans hdist hD⟩

/-! ## A large triangle (CHT Proposition 5.3) -/

/-- CHT Proposition 5.3, a large triangle: there are {lit}`1 ≤ m ≤ M`, a column {lit}`j_star` and a
value {lit}`2^(M - m) < d_star ≤ 2^(M - m + 1)` such that the triangle with top block
{lit}`(R (m - 1), j_star) + [R m - R (m - 1) + 1]` lies in the right part from column
{lit}`N'`, has entries at most {lit}`2^(M - m + 1)`, and has {lit}`d_star` at its bottom vertex
{lit}`(R m, j_star)`. -/
theorem large_triangle (e : ℕ → ℕ) (M L N N' : ℕ) (R : ℕ → ℕ)
    (_hM : 1 ≤ M) (hL : 1 ≤ L) (hN' : N' < N)
    (hRstep : ∀ m, 1 ≤ m → m ≤ M → R (m - 1) ≤ R m)
    (hbig : 2 ^ M * (2 * L + 1) < N - N' - R M)
    (hle0 : ∀ j < N, val e 0 j ≤ 2 ^ M)
    (hsem0 : ∀ i j, j + i + L ≤ N → ∃ h < L, val e i (j + h) ≠ 0)
    (hfundo : 2 ≤ val e (N - 1) 0) :
    ∃ m j_star d_star, 1 ≤ m ∧ m ≤ M ∧
      N' ≤ j_star ∧ j_star + R m < N ∧
      2 ^ (M - m) < d_star ∧ d_star ≤ 2 ^ (M - m + 1) ∧
      (∀ i j, InTriangle (R (m - 1)) j_star (R m - R (m - 1) + 1) i j →
        val e i j ≤ 2 ^ (M - m + 1)) ∧
      val e (R m) j_star = d_star := by
  have hle_all : ∀ i j, InTriangle 0 0 N i j → val e i j ≤ 2 ^ M :=
    triangle_le e (i₀ := 0) (j₀ := 0) (L := N) (fun h hh => by simpa using hle0 h hh)
  have hsem_all : ∀ i j, InTriangle 0 0 N i j → j + i + L ≤ 0 + 0 + N → ∃ h < L, val e i (j + h) ≠ 0 :=
    fun i j _ hfit => hsem0 i j (by omega)
  -- at `m = M` the row `J_M` attains a value `≥ 2 > 2^0`
  have hJM_bad : ∃ j, N' ≤ j ∧ j + R M < N ∧ 2 ^ (M - M) < val e (R M) j := by
    set lenM := N - N' - R M
    have hlenM_big : 2 ^ M * (2 * L + 1) < lenM := hbig
    set jmid := N' + lenM / 2
    obtain ⟨j'', hnt'', hd'', hdist⟩ :=
      coarse_monotonicity e 0 0 N (2 ^ M) L hL hle_all hsem_all
        (N - 1) 0 (val e (N - 1) 0) (R M) jmid (by omega)
        (by unfold InTriangle; omega) rfl
        (by unfold InTriangle; omega)
        (by omega) (by omega) (by omega)
    refine ⟨j'', ?_, ?_, ?_⟩
    · simp only [absDiff_eq] at hdist; omega
    · simp only [absDiff_eq] at hdist; omega
    · simp only [Nat.sub_self, pow_zero]; omega
  -- take the least `m ≤ M` for which `J_m` is not bounded by `2^(M - m)`
  classical
  have hex : ∃ m, m ≤ M ∧ ∃ j, N' ≤ j ∧ j + R m < N ∧ 2 ^ (M - m) < val e (R m) j :=
    ⟨M, le_refl M, hJM_bad⟩
  set m := Nat.find hex
  have hm_spec : m ≤ M ∧ ∃ j, N' ≤ j ∧ j + R m < N ∧ 2 ^ (M - m) < val e (R m) j := Nat.find_spec hex
  have hm_le : m ≤ M := hm_spec.1
  obtain ⟨j_star, hj1, hj2, hd_gt⟩ := hm_spec.2
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0, Nat.sub_zero] at hd_gt
    rw [h0] at hj2
    have := hle_all (R 0) j_star (by unfold InTriangle; omega)
    omega
  have hexp : M - (m - 1) = M - m + 1 := by omega
  have hprev : ∀ j, N' ≤ j → j + R (m - 1) < N → val e (R (m - 1)) j ≤ 2 ^ (M - m + 1) := by
    intro j h1 h2
    rw [← hexp]
    by_contra hgt
    have hlt := Nat.find_min hex (show m - 1 < m by omega)
    exact hlt ⟨by omega, j, h1, h2, by omega⟩
  have hRm_ge : R (m - 1) ≤ R m := by
    have := hRstep m hm_pos hm_le; omega
  have htri_le : ∀ i j, InTriangle (R (m - 1)) j_star (R m - R (m - 1) + 1) i j →
      val e i j ≤ 2 ^ (M - m + 1) := by
    apply triangle_le
    intro h hh
    exact hprev (j_star + h) (by omega) (by omega)
  have hd_le : val e (R m) j_star ≤ 2 ^ (M - m + 1) :=
    htri_le (R m) j_star (by unfold InTriangle; omega)
  exact ⟨m, j_star, val e (R m) j_star, hm_pos, hm_le, hj1, hj2, hd_gt, hd_le, htri_le, rfl⟩

/-! ## Good blocks (CHT Definition 5.4 and Lemma 5.5) -/

/-- CHT Definition 5.4: a good block is a maximal {lit}`{0, d}`-valued block attaining
{lit}`d`, with {lit}`d_s ≤ d ≤ D_s`, inside the triangle with top block
{lit}`(i_s, j_s) + [len_s]`. Maximal means each horizontal neighbour is outside the triangle or
has a value outside {lit}`{0, d}`. -/
def GoodBlock (e : ℕ → ℕ) (i_s j_s len_s d_s D_s i j len d : ℕ) : Prop :=
  d_s ≤ d ∧ d ≤ D_s ∧ 1 ≤ len ∧
  InTriangle i_s j_s len_s i j ∧
  j + i + len ≤ j_s + i_s + len_s ∧
  (∀ h < len, val e i (j + h) = 0 ∨ val e i (j + h) = d) ∧
  (∃ h < len, val e i (j + h) = d) ∧
  (j = j_s ∨ (val e i (j - 1) ≠ 0 ∧ val e i (j - 1) ≠ d)) ∧
  (j + i + len = j_s + i_s + len_s ∨ (val e i (j + len) ≠ 0 ∧ val e i (j + len) ≠ d))

/-- Extend a {lit}`{0, d}` block to the left until column {lit}`j_s` or a value outside
{lit}`{0, d}`. -/
theorem extend_left (e : ℕ → ℕ) (j_s i d : ℕ) :
    ∀ t j len, j = j_s + t → 1 ≤ len →
      (∀ h < len, val e i (j + h) = 0 ∨ val e i (j + h) = d) →
      ∃ j' len', j_s ≤ j' ∧ j' ≤ j ∧ j' + len' = j + len ∧
        (∀ h < len', val e i (j' + h) = 0 ∨ val e i (j' + h) = d) ∧
        (j' = j_s ∨ (val e i (j' - 1) ≠ 0 ∧ val e i (j' - 1) ≠ d)) := by
  intro t
  induction t with
  | zero =>
    intro j len hj _ hzd
    exact ⟨j, len, by omega, le_refl j, rfl, hzd, Or.inl (by omega)⟩
  | succ t ih =>
    intro j len hj hlen hzd
    by_cases hprev : val e i (j - 1) = 0 ∨ val e i (j - 1) = d
    · obtain ⟨j', len', h1, h2, h3, h4, h5⟩ :=
        ih (j - 1) (len + 1) (by omega) (by omega) (fun h hh => by
          rcases Nat.eq_zero_or_pos h with rfl | hpos
          · simpa using hprev
          · have := hzd (h - 1) (by omega)
            rwa [show j + (h - 1) = j - 1 + h by omega] at this)
      exact ⟨j', len', h1, by omega, by omega, h4, h5⟩
    · push Not at hprev
      exact ⟨j, len, by omega, le_refl j, rfl, hzd, Or.inr hprev⟩

/-- Extend a {lit}`{0, d}` block to the right until the edge {lit}`Rlim` or a value outside
{lit}`{0, d}`. -/
theorem extend_right (e : ℕ → ℕ) (Rlim i d : ℕ) :
    ∀ rem j len, j + len ≤ Rlim → Rlim - (j + len) ≤ rem → 1 ≤ len →
      (∀ h < len, val e i (j + h) = 0 ∨ val e i (j + h) = d) →
      ∃ len', len ≤ len' ∧ j + len' ≤ Rlim ∧
        (∀ h < len', val e i (j + h) = 0 ∨ val e i (j + h) = d) ∧
        (j + len' = Rlim ∨ (val e i (j + len') ≠ 0 ∧ val e i (j + len') ≠ d)) := by
  intro rem
  induction rem with
  | zero =>
    intro j len hle hrem _ hzd
    exact ⟨len, le_refl len, hle, hzd, Or.inl (by omega)⟩
  | succ rem ih =>
    intro j len hle hrem hlen hzd
    by_cases hend : j + len = Rlim
    · exact ⟨len, le_refl len, hle, hzd, Or.inl hend⟩
    · by_cases hnext : val e i (j + len) = 0 ∨ val e i (j + len) = d
      · obtain ⟨len', h1, h2, h3, h4⟩ :=
          ih j (len + 1) (by omega) (by omega) (by omega) (fun h hh => by
            by_cases hlast : h = len
            · rwa [hlast]
            · exact hzd h (by omega))
        exact ⟨len', by omega, h2, h3, h4⟩
      · push Not at hnext
        exact ⟨len, le_refl len, hle, hzd, Or.inr hnext⟩

/-- Every location {lit}`(i, jp)` of the triangle with value {lit}`d_s ≤ d ≤ D_s` lies in a good
block of value {lit}`d`. -/
theorem extend_goodBlock (e : ℕ → ℕ) (i_s j_s len_s d_s D_s i jp d : ℕ)
    (hd1 : d_s ≤ d) (hd2 : d ≤ D_s)
    (hnt : InTriangle i_s j_s len_s i jp) (hval : val e i jp = d) :
    ∃ j len, j ≤ jp ∧ jp < j + len ∧ GoodBlock e i_s j_s len_s d_s D_s i j len d := by
  obtain ⟨j1, len1, hj1, hj1_le, hsum1, hzd1, hmaxL⟩ :=
    extend_left e j_s i d (jp - j_s) jp 1 (by have := hnt.2.1; omega) (le_refl 1)
      (fun h hh => Or.inr (by rw [show h = 0 by omega, add_zero]; exact hval))
  set Rlim := j_s + i_s + len_s - i
  have hfit1 : j1 + len1 ≤ Rlim := by have := hnt.2.2; omega
  obtain ⟨len2, hlen12, hfit2, hzd2, hmaxR⟩ :=
    extend_right e Rlim i d (Rlim - (j1 + len1)) j1 len1 hfit1 (le_refl _) (by omega) hzd1
  refine ⟨j1, len2, hj1_le, by omega, hd1, hd2, by omega, ⟨hnt.1, hj1, by omega⟩, by omega,
    hzd2, ⟨jp - j1, by omega, by rwa [show j1 + (jp - j1) = jp by omega]⟩, hmaxL, ?_⟩
  rcases hmaxR with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

/-- CHT Lemma 5.5(i), coarse disjointness: two good blocks at the same depth that overlap in at
least {lit}`L` positions are the same block (same start, length and value). -/
theorem goodBlock_disjoint (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L i j₁ len₁ d₁ j₂ len₂ d₂ : ℕ)
    (hsem0 : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0)
    (hb1 : GoodBlock e i_s j_s len_s d_s D_s i j₁ len₁ d₁)
    (hb2 : GoodBlock e i_s j_s len_s d_s D_s i j₂ len₂ d₂)
    (hov : max j₁ j₂ + L ≤ min (j₁ + len₁) (j₂ + len₂)) :
    j₁ = j₂ ∧ len₁ = len₂ ∧ d₁ = d₂ := by
  obtain ⟨_, _, _, ⟨h1a, h1b, h1c⟩, h1fit, h1zd, _, h1maxL, h1maxR⟩ := hb1
  obtain ⟨_, _, _, ⟨h2a, h2b, h2c⟩, h2fit, h2zd, _, h2maxL, h2maxR⟩ := hb2
  set lo := max j₁ j₂
  obtain ⟨h, hh, hne⟩ := hsem0 i lo ⟨h1a, by omega, by omega⟩ (by omega)
  have hv1 := h1zd (lo + h - j₁) (by omega)
  rw [show j₁ + (lo + h - j₁) = lo + h by omega] at hv1
  have hv2 := h2zd (lo + h - j₂) (by omega)
  rw [show j₂ + (lo + h - j₂) = lo + h by omega] at hv2
  have hd_eq : d₁ = d₂ := by rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;> omega
  subst hd_eq
  have hj_eq : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · rcases h2maxL with hjs | ⟨hn0, hnd⟩
      · omega
      · have := h1zd (j₂ - 1 - j₁) (by omega)
        rw [show j₁ + (j₂ - 1 - j₁) = j₂ - 1 by omega] at this
        rcases this with h0 | hd
        · exact absurd h0 hn0
        · exact absurd hd hnd
    · exact heq
    · rcases h1maxL with hjs | ⟨hn0, hnd⟩
      · omega
      · have := h2zd (j₁ - 1 - j₂) (by omega)
        rw [show j₂ + (j₁ - 1 - j₂) = j₁ - 1 by omega] at this
        rcases this with h0 | hd
        · exact absurd h0 hn0
        · exact absurd hd hnd
  subst hj_eq
  have hlen_eq : len₁ = len₂ := by
    rcases lt_trichotomy len₁ len₂ with hlt | heq | hgt
    · rcases h1maxR with hlim | ⟨hn0, hnd⟩
      · omega
      · have := h2zd len₁ hlt
        rcases this with h0 | hd
        · exact absurd h0 hn0
        · exact absurd hd hnd
    · exact heq
    · rcases h2maxR with hlim | ⟨hn0, hnd⟩
      · omega
      · have := h1zd len₂ hgt
        rcases this with h0 | hd
        · exact absurd h0 hn0
        · exact absurd hd hnd
  exact ⟨rfl, hlen_eq, rfl⟩

/-- CHT Lemma 5.5(ii), parentage of good blocks: if the parent {lit}`(i - 1, j) + [len + 1]` of a
good block {lit}`(i, j) + [len]` (with {lit}`i_s < i`) is not a good block of value {lit}`d`, then
for some {lit}`d < d' ≤ D_s` the parent takes only the values {lit}`d' - d` and {lit}`d'`, and every
subblock of length {lit}`L + 1` of the parent attains {lit}`d'`. -/
theorem goodBlock_parent (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L i j len d : ℕ)
    (hL : 1 ≤ L) (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s)
    (hle : ∀ i' j', InTriangle i_s j_s len_s i' j' → val e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0)
    (hb : GoodBlock e i_s j_s len_s d_s D_s i j len d) (hi_gt : i_s < i)
    (hnot : ¬ GoodBlock e i_s j_s len_s d_s D_s (i - 1) j (len + 1) d) :
    ∃ a, 0 < a ∧ a < d ∧ a + d ≤ D_s ∧
      (∀ h < len + 1, val e (i - 1) (j + h) = a ∨ val e (i - 1) (j + h) = a + d) ∧
      (∀ s, s + (L + 1) ≤ len + 1 → ∃ h < L + 1, val e (i - 1) (j + s + h) = a + d) := by
  obtain ⟨hd1, hd2, hlen1, ⟨hba, hbb, hbc⟩, hbfit, hbzd, hbat, hbmaxL, hbmaxR⟩ := hb
  have hi1 : i = (i - 1) + 1 := by omega
  have hzd : ∀ h < len, val e ((i - 1) + 1) (j + h) = 0 ∨ val e ((i - 1) + 1) (j + h) = d := by
    rw [← hi1]; exact hbzd
  have hat : ∃ h < len, val e ((i - 1) + 1) (j + h) = d := by
    rw [← hi1]; exact hbat
  rcases parentage e (i - 1) j len d (by omega) hzd hat with
      ⟨hzdP, _, hatP⟩ | ⟨a, ha0, had, hvals, _, hat_ad⟩ | ⟨h, hh, h2d⟩
  · exfalso
    apply hnot
    refine ⟨hd1, hd2, by omega, ⟨by omega, hbb, by omega⟩, by omega, hzdP, hatP, ?_, ?_⟩
    · by_cases hjs : j = j_s
      · exact Or.inl hjs
      · rcases hbmaxL with hjs' | ⟨hn0, hnd⟩
        · exact absurd hjs' hjs
        · right
          have hstep : val e i (j - 1) = absDiff (val e (i - 1) (j - 1)) (val e (i - 1) j) := by
            conv_lhs => rw [hi1]
            rw [val_succ, show j - 1 + 1 = j by omega]
          have h0 := hzdP 0 (by omega); simp only [add_zero] at h0
          constructor <;> intro heq <;> (rw [heq] at hstep; simp only [absDiff_eq] at hstep; rcases h0 with h0 | h0 <;> omega)
    · rcases hbmaxR with hlim | ⟨hn0, hnd⟩
      · exact Or.inl (by omega)
      · right
        have hstep : val e i (j + len) = absDiff (val e (i - 1) (j + len)) (val e (i - 1) (j + (len + 1))) := by
          conv_lhs => rw [hi1]
          rw [val_succ, show j + len + 1 = j + (len + 1) by omega]
        have hlast := hzdP len (by omega)
        constructor <;> intro heq <;> (rw [heq] at hstep; simp only [absDiff_eq] at hstep; rcases hlast with hl | hl <;> omega)
  · obtain ⟨h_ad, hh_ad, hval_ad⟩ := hat_ad
    have had_le : a + d ≤ D_s := by
      rw [← hval_ad]
      exact hle _ _ ⟨by omega, by omega, by omega⟩
    refine ⟨a, ha0, had, had_le, hvals, ?_⟩
    intro s hs
    by_contra hno
    push Not at hno
    have hall_a : ∀ h < L + 1, val e (i - 1) (j + s + h) = a := by
      intro h hh
      have hv := hvals (s + h) (by omega)
      rw [show j + (s + h) = j + s + h by omega] at hv
      have hne := hno h hh
      rcases hv with hv | hv
      · exact hv
      · exact absurd hv hne
    obtain ⟨h, hh, hne0⟩ := hsem0 i (j + s) ⟨hba, by omega, by omega⟩ (by omega)
    rw [hi1, val_succ] at hne0
    have ha1 := hall_a h (by omega)
    have ha2 := hall_a (h + 1) (by omega)
    rw [show j + s + (h + 1) = j + s + h + 1 by omega] at ha2
    rw [ha1, ha2] at hne0
    simp [absDiff_eq] at hne0
  · exfalso
    have hle_h := hle (i - 1) (j + h) ⟨by omega, by omega, by omega⟩
    omega

/-- CHT Lemma 5.5(iii), inheritance of good blocks: the child {lit}`(i + 1, j) + [len - 1]` of a
good block {lit}`(i, j) + [len]` is good with the same value, provided its length is at least
{lit}`L`. -/
theorem goodBlock_child (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L i j len d : ℕ)
    (hL : 1 ≤ L) (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s)
    (hle : ∀ i' j', InTriangle i_s j_s len_s i' j' → val e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0)
    (hb : GoodBlock e i_s j_s len_s d_s D_s i j len d) (hlen_ge : L + 1 ≤ len) :
    GoodBlock e i_s j_s len_s d_s D_s (i + 1) j (len - 1) d := by
  obtain ⟨hd1, hd2, hlen1, ⟨hba, hbb, hbc⟩, hbfit, hbzd, hbat, hbmaxL, hbmaxR⟩ := hb
  have hzd_c : ∀ h < len - 1, val e (i + 1) (j + h) = 0 ∨ val e (i + 1) (j + h) = d := by
    intro h hh
    exact triangle_zero_or e (i₀ := i) (j₀ := j) (L := len) hbzd (i + 1) (j + h)
      (by unfold InTriangle; omega)
  have hat_c : ∃ h < len - 1, val e (i + 1) (j + h) = d := by
    obtain ⟨h, hh, hne⟩ := hsem0 (i + 1) j ⟨by omega, hbb, by omega⟩ (by omega)
    rcases hzd_c h (by omega) with h0 | hd
    · exact absurd h0 hne
    · exact ⟨h, by omega, hd⟩
  refine ⟨hd1, hd2, by omega, ⟨by omega, hbb, by omega⟩, by omega, hzd_c, hat_c, ?_, ?_⟩
  · by_cases hjs : j = j_s
    · exact Or.inl hjs
    · rcases hbmaxL with hjs' | ⟨hn0, hnd⟩
      · exact absurd hjs' hjs
      · right
        by_contra hbad
        have hext : val e (i + 1) (j - 1) = 0 ∨ val e (i + 1) (j - 1) = d := by tauto
        have hzd_ext : ∀ h < len, val e (i + 1) (j - 1 + h) = 0 ∨ val e (i + 1) (j - 1 + h) = d := by
          intro h hh
          rcases Nat.eq_zero_or_pos h with rfl | hpos
          · simpa using hext
          · have := hzd_c (h - 1) (by omega)
            rwa [show j + (h - 1) = j - 1 + h by omega] at this
        obtain ⟨hc, hhc, hdc⟩ := hat_c
        have hat_ext : ∃ h < len, val e (i + 1) (j - 1 + h) = d :=
          ⟨hc + 1, by omega, by rwa [show j - 1 + (hc + 1) = j + hc by omega]⟩
        rcases parentage e i (j - 1) len d (by omega) hzd_ext hat_ext with
            ⟨hzdP, _, _⟩ | ⟨a, ha0, had, hvalsP, _, _⟩ | ⟨h, hh, h2d⟩
        · have := hzdP 0 (by omega)
          simp only [add_zero] at this
          rcases this with h0 | hd
          · exact hn0 h0
          · exact hnd hd
        · obtain ⟨hI, hhI, hdI⟩ := hbat
          have := hvalsP (hI + 1) (by omega)
          rw [show j - 1 + (hI + 1) = j + hI by omega, hdI] at this
          omega
        · have hle_h := hle i (j - 1 + h) ⟨hba, by omega, by omega⟩
          omega
  · by_cases hlim : j + i + len = j_s + i_s + len_s
    · exact Or.inl (by omega)
    · rcases hbmaxR with hlim' | ⟨hn0, hnd⟩
      · exact absurd hlim' hlim
      · right
        by_contra hbad
        have hext : val e (i + 1) (j + (len - 1)) = 0 ∨ val e (i + 1) (j + (len - 1)) = d := by tauto
        have hzd_ext : ∀ h < len, val e (i + 1) (j + h) = 0 ∨ val e (i + 1) (j + h) = d := by
          intro h hh
          by_cases hlast : h = len - 1
          · rwa [hlast]
          · exact hzd_c h (by omega)
        obtain ⟨hc, hhc, hdc⟩ := hat_c
        have hat_ext : ∃ h < len, val e (i + 1) (j + h) = d := ⟨hc, by omega, hdc⟩
        rcases parentage e i j len d (by omega) hzd_ext hat_ext with
            ⟨hzdP, _, _⟩ | ⟨a, ha0, had, hvalsP, _, _⟩ | ⟨h, hh, h2d⟩
        · have := hzdP len (by omega)
          rcases this with h0 | hd
          · exact hn0 h0
          · exact hnd hd
        · obtain ⟨hI, hhI, hdI⟩ := hbat
          have := hvalsP hI (by omega)
          rw [hdI] at this
          omega
        · have hle_h := hle i (j + h) ⟨hba, by omega, by omega⟩
          omega

/-- CHT Lemma 5.5(iii), iterated: every descendant {lit}`(i + t, j) + [len - t]` of length at
least {lit}`L` is good. -/
theorem goodBlock_descendant (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L i j len d : ℕ)
    (hL : 1 ≤ L) (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s)
    (hle : ∀ i' j', InTriangle i_s j_s len_s i' j' → val e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0)
    (hb : GoodBlock e i_s j_s len_s d_s D_s i j len d) :
    ∀ t, L + t ≤ len → GoodBlock e i_s j_s len_s d_s D_s (i + t) j (len - t) d := by
  intro t
  induction t with
  | zero => intro _; simpa using hb
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hf := goodBlock_child e i_s j_s len_s d_s D_s L (i + t) j (len - t) d
      hL hd_pos h2ds hle hsem0 hprev (by omega)
    rwa [show i + t + 1 = i + (t + 1) by omega, show len - t - 1 = len - (t + 1) by omega] at hf

/-! ## Strict upward monotonicity (CHT Lemma 5.7) -/

/-- For the repair of Lemma 5.7: if a block is good at depth {lit}`i`, depth {lit}`i - t` is still
inside the triangle, and the {lit}`t`-th ancestor is not good with the same value, then for some
{lit}`s < t` the {lit}`s`-th ancestor is good and the {lit}`(s + 1)`-th is not. -/
theorem find_good_top (e : ℕ → ℕ) (i_s j_s len_s d_s D_s d : ℕ) :
    ∀ t i j len,
      GoodBlock e i_s j_s len_s d_s D_s i j len d →
      i_s + t ≤ i →
      ¬ GoodBlock e i_s j_s len_s d_s D_s (i - t) j (len + t) d →
      ∃ s < t,
        GoodBlock e i_s j_s len_s d_s D_s (i - s) j (len + s) d ∧
        ¬ GoodBlock e i_s j_s len_s d_s D_s (i - (s + 1)) j (len + (s + 1)) d := by
  intro t
  induction t with
  | zero =>
    intro i j len hb _ hnot
    simp at hnot
    exact absurd hb hnot
  | succ t ih =>
    intro i j len hb hi hnot
    by_cases ht : GoodBlock e i_s j_s len_s d_s D_s (i - t) j (len + t) d
    · exact ⟨t, Nat.lt_succ_self t, ht, hnot⟩
    · obtain ⟨s, hs, h1, h2⟩ := ih i j len hb (by omega) ht
      exact ⟨s, by omega, h1, h2⟩

/-- CHT Lemma 5.7, left side: strict upward monotonicity to the left of a good block, with the
prefix anchored at {lit}`jp`. This repairs the paper's proof, which tacitly assumes the good block
containing {lit}`p` starts at {lit}`p`. -/
theorem strict_monotonicity_left (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L : ℕ)
    (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s) (hL : 1 ≤ L)
    (hle : ∀ i' j', InTriangle i_s j_s len_s i' j' → val e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0)
    (iI jI lenI dI ip jp d : ℕ)
    (hI : GoodBlock e i_s j_s len_s d_s D_s iI jI lenI dI)
    (hnt_p : InTriangle i_s j_s len_s ip jp) (hd1 : d_s ≤ d) (hval : val e ip jp = d)
    (hgap : jp < jI)
    (hdep1 : iI + (jI - jp) + L ≤ ip) (hdep2 : ip + L ≤ iI + lenI) :
    ∃ ip' jp' d', InTriangle i_s j_s len_s ip' jp' ∧
      jp ≤ jp' ∧ jp' ≤ jp + L ∧
      ip - (jI - jp) - L ≤ ip' ∧ ip' < ip ∧
      d < d' ∧ val e ip' jp' = d' := by
  have hd2 : d ≤ D_s := by rw [← hval]; exact hle _ _ hnt_p
  obtain ⟨jJ, lenJ, hjJ_le, hjp_lt, hJ⟩ :=
    extend_goodBlock e i_s j_s len_s d_s D_s ip jp d hd1 hd2 hnt_p hval
  set g := jI - jp
  set T := g + L
  have hI_row : GoodBlock e i_s j_s len_s d_s D_s (ip - T) jI (lenI - (ip - T - iI)) dI := by
    have h1 := goodBlock_descendant e i_s j_s len_s d_s D_s L iI jI lenI dI
      hL hd_pos h2ds hle hsem0 hI (ip - T - iI) (by omega)
    rwa [show iI + (ip - T - iI) = ip - T by omega] at h1
  have hnot_top : ¬ GoodBlock e i_s j_s len_s d_s D_s (ip - T) jJ (lenJ + T) d := by
    intro htop
    have ⟨heq, _, _⟩ := goodBlock_disjoint e i_s j_s len_s d_s D_s L (ip - T)
      jJ (lenJ + T) d jI (lenI - (ip - T - iI)) dI hsem0 htop hI_row (by omega)
    omega
  obtain ⟨s, hs, hgood, hnot⟩ :=
    find_good_top e i_s j_s len_s d_s D_s d T ip jJ lenJ hJ (by have := hI.2.2.2.1.1; omega) hnot_top
  have hgood_hi : i_s < ip - s := by have := hI.2.2.2.1.1; omega
  have hnot' : ¬ GoodBlock e i_s j_s len_s d_s D_s (ip - s - 1) jJ (lenJ + s + 1) d := by
    rwa [show ip - s - 1 = ip - (s + 1) by omega, show lenJ + s + 1 = lenJ + (s + 1) by omega]
  obtain ⟨a, ha0, had, _, hvalsP, hsubP⟩ :=
    goodBlock_parent e i_s j_s len_s d_s D_s L (ip - s) jJ (lenJ + s) d
      hL hd_pos h2ds hle hsem0 hgood hgood_hi hnot'
  by_cases hsL : L ≤ s + 1
  · -- the subblock of length `L + 1` starting at `jp` fits inside the ancestor block
    obtain ⟨h, hh, hval'⟩ := hsubP (jp - jJ) (by omega)
    rw [show jJ + (jp - jJ) + h = jp + h by omega] at hval'
    refine ⟨ip - s - 1, jp + h, a + d, ⟨by omega, by have := hnt_p.2.1; omega, by have := hgood.2.2.2.2.1; omega⟩,
      by omega, by omega, by omega, by omega, by omega, hval'⟩
  · -- `s + 1 < L`: the length-`(s + 1)` ancestor of `{p}` attains `d`, so one of its two parents attains `a + d`
    have hat_anc : ∃ h < s + 1, val e (ip - s) (jp + h) = d := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ h < s + 1, val e (ip - s) (jp + h) = 0 := by
        intro h hh
        have hv := hgood.2.2.2.2.2.1 (jp - jJ + h) (by omega)
        rw [show jJ + (jp - jJ + h) = jp + h by omega] at hv
        rcases hv with hv | hv
        · exact hv
        · exact absurd hv (hno h hh)
      have hp0 := triangle_le e (i₀ := ip - s) (j₀ := jp) (L := s + 1) (d := 0)
        (fun h hh => by rw [hall0 h hh]) ip jp
        (by unfold InTriangle; omega)
      omega
    obtain ⟨h, hh, hdh⟩ := hat_anc
    have heq_s : ip - s = (ip - s - 1) + 1 := by omega
    rw [heq_s, val_succ] at hdh
    have hv1 := hvalsP (jp - jJ + h) (by omega)
    have hv2 := hvalsP (jp - jJ + h + 1) (by omega)
    rw [show jJ + (jp - jJ + h) = jp + h by omega] at hv1
    rw [show jJ + (jp - jJ + h + 1) = jp + h + 1 by omega] at hv2
    simp only [absDiff_eq] at hdh
    rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2
    · omega
    · refine ⟨ip - s - 1, jp + h + 1, a + d,
        ⟨by omega, by have := hnt_p.2.1; omega, by have := hgood.2.2.2.2.1; omega⟩,
        by omega, by omega, by omega, by omega, by omega, hv2⟩
    · refine ⟨ip - s - 1, jp + h, a + d,
        ⟨by omega, by have := hnt_p.2.1; omega, by have := hgood.2.2.2.2.1; omega⟩,
        by omega, by omega, by omega, by omega, by omega, hv1⟩
    · omega

/-- CHT Lemma 5.7, right side: strict upward monotonicity to the right of a good block, with the
suffix anchored at the right position {lit}`jp + ip` of {lit}`p`. -/
theorem strict_monotonicity_right (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L : ℕ)
    (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s) (hL : 1 ≤ L)
    (hle : ∀ i' j', InTriangle i_s j_s len_s i' j' → val e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0)
    (iI jI lenI dI ip jp d : ℕ)
    (hI : GoodBlock e i_s j_s len_s d_s D_s iI jI lenI dI)
    (hnt_p : InTriangle i_s j_s len_s ip jp) (hd1 : d_s ≤ d) (hval : val e ip jp = d)
    (hgap : jI + iI + lenI ≤ jp + ip)
    (hdep1 : iI + (jp + ip + 1 - (jI + iI + lenI)) + L ≤ ip) (hdep2 : ip + L ≤ iI + lenI) :
    ∃ ip' jp' d', InTriangle i_s j_s len_s ip' jp' ∧
      jp + ip - L ≤ jp' + ip' ∧ jp' + ip' ≤ jp + ip ∧
      ip - (jp + ip + 1 - (jI + iI + lenI)) - L ≤ ip' ∧ ip' < ip ∧
      d < d' ∧ val e ip' jp' = d' := by
  have hd2 : d ≤ D_s := by rw [← hval]; exact hle _ _ hnt_p
  obtain ⟨jJ, lenJ, hjJ_le, hjp_lt, hJ⟩ :=
    extend_goodBlock e i_s j_s len_s d_s D_s ip jp d hd1 hd2 hnt_p hval
  set g := jp + ip + 1 - (jI + iI + lenI)
  set T := g + L
  have hI_row : GoodBlock e i_s j_s len_s d_s D_s (ip - T) jI (lenI - (ip - T - iI)) dI := by
    have h1 := goodBlock_descendant e i_s j_s len_s d_s D_s L iI jI lenI dI
      hL hd_pos h2ds hle hsem0 hI (ip - T - iI) (by omega)
    rwa [show iI + (ip - T - iI) = ip - T by omega] at h1
  have hnot_top : ¬ GoodBlock e i_s j_s len_s d_s D_s (ip - T) jJ (lenJ + T) d := by
    intro htop
    -- the ancestor block meets the row of the good block in its last `L` positions
    have ⟨heq, hlen_eq, _⟩ := goodBlock_disjoint e i_s j_s len_s d_s D_s L (ip - T)
      jJ (lenJ + T) d jI (lenI - (ip - T - iI)) dI hsem0 htop hI_row (by omega)
    omega
  obtain ⟨s, hs, hgood, hnot⟩ :=
    find_good_top e i_s j_s len_s d_s D_s d T ip jJ lenJ hJ (by have := hI.2.2.2.1.1; omega) hnot_top
  have hgood_hi : i_s < ip - s := by have := hI.2.2.2.1.1; omega
  have hnot' : ¬ GoodBlock e i_s j_s len_s d_s D_s (ip - s - 1) jJ (lenJ + s + 1) d := by
    rwa [show ip - s - 1 = ip - (s + 1) by omega, show lenJ + s + 1 = lenJ + (s + 1) by omega]
  obtain ⟨a, ha0, had, _, hvalsP, hsubP⟩ :=
    goodBlock_parent e i_s j_s len_s d_s D_s L (ip - s) jJ (lenJ + s) d
      hL hd_pos h2ds hle hsem0 hgood hgood_hi hnot'
  by_cases hsL : L ≤ s + 1
  · -- the suffix of length `L + 1` ending at `jp + s + 1` (right position `jp + ip`)
    set start := jp + s + 1 - L
    obtain ⟨h, hh, hval'⟩ := hsubP (start - jJ) (by omega)
    rw [show jJ + (start - jJ) + h = start + h by omega] at hval'
    refine ⟨ip - s - 1, start + h, a + d,
      ⟨by omega, by have := hgood.2.2.2.1.2.1; omega, by have := hgood.2.2.2.2.1; omega⟩,
      by omega, by omega, by omega, by omega, by omega, hval'⟩
  · -- `s + 1 < L`: the length-`(s + 1)` ancestor of `{p}` attains `d`
    have hat_anc : ∃ h < s + 1, val e (ip - s) (jp + h) = d := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ h < s + 1, val e (ip - s) (jp + h) = 0 := by
        intro h hh
        have hv := hgood.2.2.2.2.2.1 (jp - jJ + h) (by omega)
        rw [show jJ + (jp - jJ + h) = jp + h by omega] at hv
        rcases hv with hv | hv
        · exact hv
        · exact absurd hv (hno h hh)
      have hp0 := triangle_le e (i₀ := ip - s) (j₀ := jp) (L := s + 1) (d := 0)
        (fun h hh => by rw [hall0 h hh]) ip jp
        (by unfold InTriangle; omega)
      omega
    obtain ⟨h, hh, hdh⟩ := hat_anc
    have heq_s : ip - s = (ip - s - 1) + 1 := by omega
    rw [heq_s, val_succ] at hdh
    have hv1 := hvalsP (jp - jJ + h) (by omega)
    have hv2 := hvalsP (jp - jJ + h + 1) (by omega)
    rw [show jJ + (jp - jJ + h) = jp + h by omega] at hv1
    rw [show jJ + (jp - jJ + h + 1) = jp + h + 1 by omega] at hv2
    simp only [absDiff_eq] at hdh
    rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2
    · omega
    · refine ⟨ip - s - 1, jp + h + 1, a + d,
        ⟨by omega, by have := hnt_p.2.1; omega, by have := hgood.2.2.2.2.1; omega⟩,
        by omega, by omega, by omega, by omega, by omega, hv2⟩
    · refine ⟨ip - s - 1, jp + h, a + d,
        ⟨by omega, by have := hnt_p.2.1; omega, by have := hgood.2.2.2.2.1; omega⟩,
        by omega, by omega, by omega, by omega, by omega, hv1⟩
    · omega

/-! ## Good blocks are small or huge (CHT Lemma 5.8) -/

/-- Lemma 5.7 iterated on the left: {lit}`r` steps reach a value at least {lit}`d₀ + r`. -/
theorem iterate_left (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L M : ℕ)
    (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s) (hL : 1 ≤ L)
    (hle : ∀ i' j', InTriangle i_s j_s len_s i' j' → val e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0)
    (iI jI lenI dI : ℕ) (hI : GoodBlock e i_s j_s len_s d_s D_s iI jI lenI dI) :
    ∀ r, ∀ ip jp d,
      InTriangle i_s j_s len_s ip jp → d_s ≤ d → val e ip jp = d →
      r * L < jI - jp → jI - jp ≤ 5 * L * 2 ^ M →
      iI + r * (5 * L * 2 ^ M + L) + (5 * L * 2 ^ M + L) ≤ ip → ip + L ≤ iI + lenI →
      ∃ ip' jp' d', InTriangle i_s j_s len_s ip' jp' ∧ d + r ≤ d' ∧ val e ip' jp' = d' := by
  intro r
  induction r with
  | zero =>
    intro ip jp d hnt _ hval _ _ _ _
    exact ⟨ip, jp, d, hnt, by omega, hval⟩
  | succ r ih =>
    intro ip jp d hnt hd hval hgap_lo hgap_hi hdep1 hdep2
    obtain ⟨ip1, jp1, d1, hnt1, hjp1_lo, hjp1_hi, hip1_lo, hip1_lt, hd1_gt, hval1⟩ :=
      strict_monotonicity_left e i_s j_s len_s d_s D_s L hd_pos h2ds hL hle hsem0
        iI jI lenI dI ip jp d hI hnt hd hval (by
          have hmul : (r + 1) * L = r * L + L := by ring
          omega) (by omega) hdep2
    obtain ⟨ip', jp', d', hnt', hd', hval'⟩ :=
      ih ip1 jp1 d1 hnt1 (by omega) hval1 (by
        have hmul : (r + 1) * L = r * L + L := by ring
        omega) (by omega) (by
        have hstep : (r + 1) * (5 * L * 2 ^ M + L) = r * (5 * L * 2 ^ M + L) + (5 * L * 2 ^ M + L) := by ring
        omega) (by omega)
    exact ⟨ip', jp', d', hnt', by omega, hval'⟩

/-- Lemma 5.7 iterated on the right: {lit}`r` steps reach a value at least {lit}`d₀ + r`. -/
theorem iterate_right (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L M : ℕ)
    (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s) (hL : 1 ≤ L)
    (hle : ∀ i' j', InTriangle i_s j_s len_s i' j' → val e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0)
    (iI jI lenI dI : ℕ) (hI : GoodBlock e i_s j_s len_s d_s D_s iI jI lenI dI) :
    ∀ r, ∀ ip jp d,
      InTriangle i_s j_s len_s ip jp → d_s ≤ d → val e ip jp = d →
      r * L < jp + ip + 1 - (jI + iI + lenI) → jp + ip + 1 - (jI + iI + lenI) ≤ 5 * L * 2 ^ M →
      jI + iI + lenI ≤ jp + ip →
      iI + r * (5 * L * 2 ^ M + L) + (5 * L * 2 ^ M + L) ≤ ip → ip + L ≤ iI + lenI →
      ∃ ip' jp' d', InTriangle i_s j_s len_s ip' jp' ∧ d + r ≤ d' ∧ val e ip' jp' = d' := by
  intro r
  induction r with
  | zero =>
    intro ip jp d hnt _ hval _ _ _ _ _
    exact ⟨ip, jp, d, hnt, by omega, hval⟩
  | succ r ih =>
    intro ip jp d hnt hd hval hgap_lo hgap_hi hge hdep1 hdep2
    obtain ⟨ip1, jp1, d1, hnt1, hjr1_lo, hjr1_hi, hip1_lo, hip1_lt, hd1_gt, hval1⟩ :=
      strict_monotonicity_right e i_s j_s len_s d_s D_s L hd_pos h2ds hL hle hsem0
        iI jI lenI dI ip jp d hI hnt hd hval hge (by omega) hdep2
    obtain ⟨ip', jp', d', hnt', hd', hval'⟩ :=
      ih ip1 jp1 d1 hnt1 (by omega) hval1 (by
        have hmul : (r + 1) * L = r * L + L := by ring
        omega) (by omega) (by
        have hmul : (r + 1) * L = r * L + L := by ring
        omega) (by
        have hstep : (r + 1) * (5 * L * 2 ^ M + L) = r * (5 * L * 2 ^ M + L) + (5 * L * 2 ^ M + L) := by ring
        omega) (by omega)
    exact ⟨ip', jp', d', hnt', by omega, hval'⟩

/-- CHT Lemma 5.8, good blocks are small or huge: a good block either has length at most
{lit}`6 * L * 4^M`, or fills its row of the triangle except at most {lit}`5 * L * 2^M` positions
at each end. The paper's threshold is {lit}`100 * L * 4^M`. The smaller one uses that Lemma 5.7
is iterated at most {lit}`D_s - d_s + 1 ≤ 2^(M - 1)` times, each step costing at most
{lit}`5 * L * 2^M + L` rows. -/
theorem goodBlock_small_or_huge (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L M : ℕ)
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s)
    (hDs_le : D_s ≤ 2 ^ M) (hdiff_le : 2 * (D_s - d_s + 1) ≤ 2 ^ M)
    (hle : ∀ i' j', InTriangle i_s j_s len_s i' j' → val e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0)
    (hfundo : val e (i_s + len_s - 1) j_s = d_s) (hlen_s : 1 ≤ len_s)
    (iI jI lenI dI : ℕ) (hI : GoodBlock e i_s j_s len_s d_s D_s iI jI lenI dI) :
    lenI ≤ 6 * L * 4 ^ M ∨
    (jI ≤ j_s + 5 * L * 2 ^ M ∧ j_s + i_s + len_s ≤ jI + iI + lenI + 5 * L * 2 ^ M) := by
  by_cases hsmall : lenI ≤ 6 * L * 4 ^ M
  · exact Or.inl hsmall
  · right
    have ⟨_, _, _, ⟨hIa, hIb, hIc⟩, hIfit, _, _, _, _⟩ := hI
    have hbig : 6 * L * 4 ^ M < lenI := by omega
    have h4M : 4 ^ M = 2 ^ M * 2 ^ M := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
    have h2M_pos : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by norm_num)
    have h2M_ge2 : 2 ≤ 2 ^ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
    set r := D_s - d_s + 1
    have hr_le : r ≤ 2 ^ M := by omega
    have hL2M_ge : L ≤ L * 2 ^ M := Nat.le_mul_of_pos_right L h2M_pos
    have hL2M_ge2 : 2 ≤ L * 2 ^ M := by
      calc 2 = 1 * 2 := by norm_num
        _ ≤ L * 2 ^ M := Nat.mul_le_mul hL h2M_ge2
    have h5L2M : 5 * (L * 2 ^ M) = 5 * L * 2 ^ M := by ring
    have h3L2M : 3 * (L * 2 ^ M) = 3 * L * 2 ^ M := by ring
    have hlen_margin : r * (5 * L * 2 ^ M + L) + (5 * L * 2 ^ M + L) + L ≤ lenI := by
      -- with `X = 2^M ≥ 2` and `2 r ≤ X`:
      -- `2 ((r + 1) (5 L X + L) + L) ≤ (X + 2) (5 L X + L) + 2 L ≤ 12 L X²`
      set X := 2 ^ M
      have h1 : 2 * ((r + 1) * (5 * L * X + L)) ≤ (X + 2) * (5 * L * X + L) := by
        calc 2 * ((r + 1) * (5 * L * X + L)) = (2 * r + 2) * (5 * L * X + L) := by ring
          _ ≤ (X + 2) * (5 * L * X + L) := Nat.mul_le_mul_right _ (by omega)
      have hLX : 2 * L ≤ L * X := by
        calc 2 * L = L * 2 := by ring
          _ ≤ L * X := Nat.mul_le_mul_left L h2M_ge2
      have hLXX : 2 * (L * X) ≤ L * X * X := by
        calc 2 * (L * X) = L * X * 2 := by ring
          _ ≤ L * X * X := Nat.mul_le_mul_left _ h2M_ge2
      have h2 : (X + 2) * (5 * L * X + L) + 2 * L = 5 * (L * X * X) + 11 * (L * X) + 2 * L + 2 * L := by
        ring
      have h6 : 6 * L * 4 ^ M = 6 * (L * X * X) := by rw [h4M]; ring
      have h4 : r * (5 * L * X + L) + (5 * L * X + L) = (r + 1) * (5 * L * X + L) := by ring
      omega
    have hD_bound : D_s * (2 * L + 1) ≤ 3 * (L * 2 ^ M) := by
      have h1 : 2 * L + 1 ≤ 3 * L := by omega
      calc D_s * (2 * L + 1) ≤ 2 ^ M * (3 * L) := Nat.mul_le_mul hDs_le h1
        _ = 3 * (L * 2 ^ M) := by ring
    have hrL_le : r * L ≤ L * 2 ^ M := by
      calc r * L ≤ 2 ^ M * L := Nat.mul_le_mul_right L hr_le
        _ = L * 2 ^ M := by ring
    constructor
    · -- left bound: `jI ≤ j_s + 5 * L * 2^M`
      by_contra hLbad
      have hjI_gt : j_s + 5 * L * 2 ^ M < jI := by omega
      set ip0 := iI + lenI - L
      set jref := jI - 3 * L * 2 ^ M
      have hnt_ref : InTriangle i_s j_s len_s ip0 jref := by
        unfold InTriangle; omega
      obtain ⟨jp0, hnt0, hd0, hdist0⟩ :=
        coarse_monotonicity e i_s j_s len_s D_s L hL hle hsem0
          (i_s + len_s - 1) j_s d_s ip0 jref hd_pos
          (inTriangle_bottom hlen_s) hfundo hnt_ref
          (by omega) (by omega) (by omega)
      have hdist_le : 2 * absDiff jp0 jref ≤ 3 * L * 2 ^ M := by omega
      have hgap0_lo : r * L < jI - jp0 := by
        simp only [absDiff_eq] at hdist_le; omega
      have hgap0_hi : jI - jp0 ≤ 5 * L * 2 ^ M := by
        simp only [absDiff_eq] at hdist_le; omega
      obtain ⟨ip', jp', d', hnt', hd', hval'⟩ :=
        iterate_left e i_s j_s len_s d_s D_s L M hd_pos h2ds hL hle hsem0 iI jI lenI dI hI
          r ip0 jp0 (val e ip0 jp0) hnt0 hd0 rfl hgap0_lo hgap0_hi (by omega) (by omega)
      have hle' := hle ip' jp' hnt'
      omega
    · -- right bound: `j_s + i_s + len_s ≤ jI + iI + lenI + 5 * L * 2^M`
      by_contra hRbad
      have hjR_gt : jI + iI + lenI + 5 * L * 2 ^ M < j_s + i_s + len_s := by omega
      set ip0 := iI + lenI - L
      set jref := jI + 3 * L * 2 ^ M + L
      have hnt_ref : InTriangle i_s j_s len_s ip0 jref := by
        unfold InTriangle; omega
      obtain ⟨jp0, hnt0, hd0, hdist0⟩ :=
        coarse_monotonicity e i_s j_s len_s D_s L hL hle hsem0
          (i_s + len_s - 1) j_s d_s ip0 jref hd_pos
          (inTriangle_bottom hlen_s) hfundo hnt_ref
          (by omega) (by omega) (by omega)
      have hdist_le : 2 * absDiff jp0 jref ≤ 3 * L * 2 ^ M := by omega
      have hgap0_lo : r * L < jp0 + ip0 + 1 - (jI + iI + lenI) := by
        simp only [absDiff_eq] at hdist_le; omega
      have hgap0_hi : jp0 + ip0 + 1 - (jI + iI + lenI) ≤ 5 * L * 2 ^ M := by
        simp only [absDiff_eq] at hdist_le; omega
      have hge0 : jI + iI + lenI ≤ jp0 + ip0 := by
        simp only [absDiff_eq] at hdist_le; omega
      obtain ⟨ip', jp', d', hnt', hd', hval'⟩ :=
        iterate_right e i_s j_s len_s d_s D_s L M hd_pos h2ds hL hle hsem0 iI jI lenI dI hI
          r ip0 jp0 (val e ip0 jp0) hnt0 hd0 rfl hgap0_lo hgap0_hi hge0 (by omega) (by omega)
      have hle' := hle ip' jp' hnt'
      omega

/-! ## A sharper Lemma 5.8

The proof above locates its starting point with {lit}`coarse_monotonicity`, whose radius
{lit}`D * (2 * L + 1)` ignores that the target value is already {lit}`d_s > D / 2`. Lemma 5.1 gives
the radius {lit}`(D - d_s + 1) * (2 * L + 1)`, at most {lit}`Z * (2 * L + 1)` when
{lit}`D - d_s + 1 ≤ Z`. Placing the reference point just far enough from the good block that the
gap exceeds {lit}`Z * L` leaves a gap of at most {lit}`(3 * L + 2) * Z`, so the margin drops to
{lit}`(2 * L + 1) * Z` and the length threshold to {lit}`Z * ((3 * L + 2) * Z + L) + L`. -/

/-- CHT Lemma 5.2 with the radius of Lemma 5.1: {lit}`2 * |j'' - j'| ≤ (D - d + 1) * (2 * L + 1)`. -/
theorem coarse_monotonicity_sharp (e : ℕ → ℕ) (i_amb j_amb len_amb D L : ℕ) (hL : 1 ≤ L)
    (hle : ∀ i j, InTriangle i_amb j_amb len_amb i j → val e i j ≤ D)
    (hsem0 : ∀ i j, InTriangle i_amb j_amb len_amb i j →
      j + i + L ≤ j_amb + i_amb + len_amb → ∃ h < L, val e i (j + h) ≠ 0)
    (ip jp d i' j' : ℕ) (hd : 1 ≤ d)
    (hnt_p : InTriangle i_amb j_amb len_amb ip jp) (hval : val e ip jp = d)
    (hnt' : InTriangle i_amb j_amb len_amb i' j')
    (hcone1 : i' ≤ ip) (hcone2 : jp ≤ j') (hcone3 : j' + i' ≤ jp + ip) :
    ∃ j'', InTriangle i_amb j_amb len_amb i' j'' ∧ d ≤ val e i' j'' ∧
      2 * absDiff j'' j' ≤ (D - d + 1) * (2 * L + 1) := by
  obtain ⟨j'', hnt'', hd'', hdist⟩ :=
    coarse_monotonicity_aux e i_amb j_amb len_amb D L hL hle hsem0 (ip - i_amb) ip jp 1 d i' j'
      (by have := hnt_p.1; omega) hd (le_refl 1) hL hnt_p (by have := hnt_p.2.2; omega)
      (fun h hh => Or.inr (by rw [show h = 0 by omega, add_zero]; exact hval))
      ⟨0, by omega, by rw [add_zero]; exact hval⟩ hnt' hcone1
  have hzero : absDiff (2 * j' + i') (2 * jp + ip + (1 - 1)) ≤ ip - i' := by
    simp only [absDiff_eq]; omega
  have hsub0 : absDiff (2 * j' + i') (2 * jp + ip + (1 - 1)) - (ip - i') - (1 - 1) = 0 := by omega
  rw [hsub0, zero_add] at hdist
  exact ⟨j'', hnt'', hd'', hdist⟩

/-- Lemma 5.7 iterated on the left, with gap bound {lit}`G`: {lit}`r` steps reach a value at least
{lit}`d₀ + r`, each step costing at most {lit}`G + L` rows. -/
theorem iterate_left_gen (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L G : ℕ)
    (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s) (hL : 1 ≤ L)
    (hle : ∀ i' j', InTriangle i_s j_s len_s i' j' → val e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0)
    (iI jI lenI dI : ℕ) (hI : GoodBlock e i_s j_s len_s d_s D_s iI jI lenI dI) :
    ∀ r, ∀ ip jp d,
      InTriangle i_s j_s len_s ip jp → d_s ≤ d → val e ip jp = d →
      r * L < jI - jp → jI - jp ≤ G →
      iI + r * (G + L) ≤ ip → ip + L ≤ iI + lenI →
      ∃ ip' jp' d', InTriangle i_s j_s len_s ip' jp' ∧ d + r ≤ d' ∧ val e ip' jp' = d' := by
  intro r
  induction r with
  | zero =>
    intro ip jp d hnt _ hval _ _ _ _
    exact ⟨ip, jp, d, hnt, by omega, hval⟩
  | succ r ih =>
    intro ip jp d hnt hd hval hgap_lo hgap_hi hdep1 hdep2
    have hmul : (r + 1) * L = r * L + L := by ring
    have hstep : (r + 1) * (G + L) = r * (G + L) + (G + L) := by ring
    obtain ⟨ip1, jp1, d1, hnt1, hjp1_lo, hjp1_hi, hip1_lo, hip1_lt, hd1_gt, hval1⟩ :=
      strict_monotonicity_left e i_s j_s len_s d_s D_s L hd_pos h2ds hL hle hsem0
        iI jI lenI dI ip jp d hI hnt hd hval (by omega) (by omega) hdep2
    obtain ⟨ip', jp', d', hnt', hd', hval'⟩ :=
      ih ip1 jp1 d1 hnt1 (by omega) hval1 (by omega) (by omega) (by omega) (by omega)
    exact ⟨ip', jp', d', hnt', by omega, hval'⟩

/-- Lemma 5.7 iterated on the right, with gap bound {lit}`G`. -/
theorem iterate_right_gen (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L G : ℕ)
    (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s) (hL : 1 ≤ L)
    (hle : ∀ i' j', InTriangle i_s j_s len_s i' j' → val e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0)
    (iI jI lenI dI : ℕ) (hI : GoodBlock e i_s j_s len_s d_s D_s iI jI lenI dI) :
    ∀ r, ∀ ip jp d,
      InTriangle i_s j_s len_s ip jp → d_s ≤ d → val e ip jp = d →
      r * L < jp + ip + 1 - (jI + iI + lenI) → jp + ip + 1 - (jI + iI + lenI) ≤ G →
      jI + iI + lenI ≤ jp + ip →
      iI + r * (G + L) ≤ ip → ip + L ≤ iI + lenI →
      ∃ ip' jp' d', InTriangle i_s j_s len_s ip' jp' ∧ d + r ≤ d' ∧ val e ip' jp' = d' := by
  intro r
  induction r with
  | zero =>
    intro ip jp d hnt _ hval _ _ _ _ _
    exact ⟨ip, jp, d, hnt, by omega, hval⟩
  | succ r ih =>
    intro ip jp d hnt hd hval hgap_lo hgap_hi hge hdep1 hdep2
    have hmul : (r + 1) * L = r * L + L := by ring
    have hstep : (r + 1) * (G + L) = r * (G + L) + (G + L) := by ring
    obtain ⟨ip1, jp1, d1, hnt1, hjr1_lo, hjr1_hi, hip1_lo, hip1_lt, hd1_gt, hval1⟩ :=
      strict_monotonicity_right e i_s j_s len_s d_s D_s L hd_pos h2ds hL hle hsem0
        iI jI lenI dI ip jp d hI hnt hd hval hge (by omega) hdep2
    obtain ⟨ip', jp', d', hnt', hd', hval'⟩ :=
      ih ip1 jp1 d1 hnt1 (by omega) hval1 (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨ip', jp', d', hnt', by omega, hval'⟩

/-- CHT Lemma 5.8 with the sharper margin. If {lit}`D_s - d_s + 1 ≤ Z`, a good block either has
length at most {lit}`Z * ((3 * L + 2) * Z + L) + L`, or fills its row of the triangle except at
most {lit}`(2 * L + 1) * Z` positions at each end. With {lit}`Z = 2^(M - 1)` the threshold is about
{lit}`(3 / 4) * L * 4^M` and the margin about {lit}`L * 2^M`, against {lit}`6 * L * 4^M` and
{lit}`5 * L * 2^M` in {lit}`goodBlock_small_or_huge`. -/
theorem goodBlock_small_or_huge_sharp (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L Z : ℕ)
    (hL : 1 ≤ L) (hZ : 1 ≤ Z) (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s)
    (hdiff_le : D_s - d_s + 1 ≤ Z)
    (hle : ∀ i' j', InTriangle i_s j_s len_s i' j' → val e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0)
    (hfundo : val e (i_s + len_s - 1) j_s = d_s) (hlen_s : 1 ≤ len_s)
    (iI jI lenI dI : ℕ) (hI : GoodBlock e i_s j_s len_s d_s D_s iI jI lenI dI) :
    lenI ≤ Z * ((3 * L + 2) * Z + L) + L ∨
    (jI ≤ j_s + (2 * L + 1) * Z ∧ j_s + i_s + len_s ≤ jI + iI + lenI + (2 * L + 1) * Z) := by
  by_cases hsmall : lenI ≤ Z * ((3 * L + 2) * Z + L) + L
  · exact Or.inl hsmall
  · right
    have ⟨_, _, _, ⟨hIa, hIb, hIc⟩, hIfit, _, _, _, _⟩ := hI
    -- one atom `P = L * Z` for omega; `r = D_s - d_s + 1`, gap bound `(3L+2)Z`, margin `(2L+1)Z`
    obtain ⟨P, hP⟩ : ∃ P, L * Z = P := ⟨_, rfl⟩
    have hA : (2 * L + 1) * Z = 2 * P + Z := by rw [← hP]; ring
    have hG : (3 * L + 2) * Z = 3 * P + 2 * Z := by rw [← hP]; ring
    have hrL : (D_s - d_s + 1) * L ≤ P := by
      calc (D_s - d_s + 1) * L ≤ Z * L := Nat.mul_le_mul_right L hdiff_le
        _ = P := by rw [← hP]; ring
    have hrad : (D_s - d_s + 1) * (2 * L + 1) ≤ 2 * P + Z := by
      calc (D_s - d_s + 1) * (2 * L + 1) ≤ Z * (2 * L + 1) := Nat.mul_le_mul_right _ hdiff_le
        _ = 2 * P + Z := by rw [← hP]; ring
    have hrows : (D_s - d_s + 1) * ((3 * L + 2) * Z + L) + L < lenI := by
      have : (D_s - d_s + 1) * ((3 * L + 2) * Z + L) ≤ Z * ((3 * L + 2) * Z + L) :=
        Nat.mul_le_mul_right _ hdiff_le
      omega
    have hLZ : L ≤ P := by rw [← hP]; exact Nat.le_mul_of_pos_right L hZ
    constructor
    · -- left bound: `jI ≤ j_s + (2L+1)Z`
      by_contra hLbad
      have hnt_ref : InTriangle i_s j_s len_s (iI + lenI - L) (jI - (2 * L + 1) * Z) := by
        unfold InTriangle; omega
      obtain ⟨jp0, hnt0, hd0, hdist0⟩ :=
        coarse_monotonicity_sharp e i_s j_s len_s D_s L hL hle hsem0
          (i_s + len_s - 1) j_s d_s (iI + lenI - L) (jI - (2 * L + 1) * Z) hd_pos
          (inTriangle_bottom hlen_s) hfundo hnt_ref
          (by omega) (by omega) (by omega)
      have hd2 := le_trans hdist0 hrad
      simp only [absDiff_eq] at hd2
      obtain ⟨ip', jp', d', hnt', hd', hval'⟩ :=
        iterate_left_gen e i_s j_s len_s d_s D_s L ((3 * L + 2) * Z) hd_pos h2ds hL hle hsem0
          iI jI lenI dI hI (D_s - d_s + 1) (iI + lenI - L) jp0 (val e (iI + lenI - L) jp0)
          hnt0 hd0 rfl (by omega) (by omega) (by omega) (by omega)
      have hle' := hle ip' jp' hnt'
      omega
    · -- right bound: `j_s + i_s + len_s ≤ jI + iI + lenI + (2L+1)Z`
      by_contra hRbad
      have hnt_ref :
          InTriangle i_s j_s len_s (iI + lenI - L) (jI + L + (2 * L + 1) * Z - 1) := by
        unfold InTriangle; omega
      obtain ⟨jp0, hnt0, hd0, hdist0⟩ :=
        coarse_monotonicity_sharp e i_s j_s len_s D_s L hL hle hsem0
          (i_s + len_s - 1) j_s d_s (iI + lenI - L) (jI + L + (2 * L + 1) * Z - 1) hd_pos
          (inTriangle_bottom hlen_s) hfundo hnt_ref
          (by omega) (by omega) (by omega)
      have hd2 := le_trans hdist0 hrad
      simp only [absDiff_eq] at hd2
      obtain ⟨ip', jp', d', hnt', hd', hval'⟩ :=
        iterate_right_gen e i_s j_s len_s d_s D_s L ((3 * L + 2) * Z) hd_pos h2ds hL hle hsem0
          iI jI lenI dI hI (D_s - d_s + 1) (iI + lenI - L) jp0 (val e (iI + lenI - L) jp0)
          hnt0 hd0 rfl (by omega) (by omega) (by omega) (by omega) (by omega)
      have hle' := hle ip' jp' hnt'
      omega

/-! ## The deterministic criterion (CHT Theorem 1.6) -/

/-- CHT Theorem 1.6 with separate scales. The tower window {lit}`S m` replaces the paper's
subtriangle of side {lit}`R (m - 1)`, and {lit}`K m` is the length of the forbidden
{lit}`{0, d}` blocks. Suppose {lit}`S m ≥ 6 * L * 8^M`,
{lit}`R (m - 1) + S m + K m + 10 * L * 2^M ≤ R m` for {lit}`1 ≤ m ≤ M`,
{lit}`2^M * (2 * L + 1) < N - N' - R M`, and the entries {lit}`e 0, …, e (N - 1)` satisfy:
- (i) {lit}`e j ≤ 2^M` for every {lit}`j < N`;
- (ii) no row of the triangle over them holds {lit}`L` zeros in a row;
- (iii) no block from column {lit}`N'` on, at depth at most {lit}`R (m - 1) + S m` and of length
  at least {lit}`K m`, is valued in {lit}`{0, d}` with {lit}`2^(M - m) < d ≤ 2^(M - m + 1)`, for
  {lit}`1 ≤ m ≤ M`.

Then the bottom entry {lit}`val e (N - 1) 0` is 0 or 1. The scales only need to grow
additively, where the paper's {lit}`R m ≥ 4 * R (m - 1)` makes them grow geometrically. -/
theorem deterministic_criterion_gen (e : ℕ → ℕ) (M L N N' : ℕ) (R S K : ℕ → ℕ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN' : N' < N)
    (hS : ∀ m, 1 ≤ m → m ≤ M → 6 * L * 8 ^ M ≤ S m)
    (hstep : ∀ m, 1 ≤ m → m ≤ M → R (m - 1) + S m + K m + 10 * L * 2 ^ M ≤ R m)
    (hbig : 2 ^ M * (2 * L + 1) < N - N' - R M)
    (h_i : ∀ j < N, val e 0 j ≤ 2 ^ M)
    (h_ii : ∀ i j, j + i + L ≤ N → ∃ h < L, val e i (j + h) ≠ 0)
    (h_iii : ∀ m d i j k,
      1 ≤ m → m ≤ M → 2 ^ (M - m) < d → d ≤ 2 ^ (M - m + 1) →
      i ≤ R (m - 1) + S m → K m ≤ k →
      N' ≤ j → j + i + k ≤ N →
      ∃ h < k, val e i (j + h) ≠ 0 ∧ val e i (j + h) ≠ d) :
    val e (N - 1) 0 ≤ 1 := by
  by_contra hgt
  have hfundo : 2 ≤ val e (N - 1) 0 := by omega
  -- 1. Proposition 5.3: a large triangle between rows `R (m - 1)` and `R m`
  obtain ⟨m, j_s, d_s, hm1, hmM, hj_s1, hj_s2, hd_s_gt, hd_s_le, htri_le, hval_fundo⟩ :=
    large_triangle e M L N N' R hM hL hN'
      (fun m hm hmM => by have := hstep m hm hmM; omega) hbig h_i h_ii hfundo
  set i_s := R (m - 1)
  set len_s := R m - R (m - 1) + 1
  set D_s := 2 ^ (M - m + 1)
  set W := S m
  have hRm_step := hstep m hm1 hmM
  have hW_big : 6 * L * 8 ^ M ≤ W := hS m hm1 hmM
  have h2ds : D_s < 2 * d_s := by
    have : D_s = 2 * 2 ^ (M - m) := by
      show 2 ^ (M - m + 1) = 2 * 2 ^ (M - m); rw [pow_succ, mul_comm]
    omega
  have hDs_le_2M : D_s ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdiff_lt : 2 * (D_s - d_s + 1) ≤ 2 ^ M := by
    have : D_s = 2 * 2 ^ (M - m) := by
      show 2 ^ (M - m + 1) = 2 * 2 ^ (M - m); rw [pow_succ, mul_comm]
    omega
  have hsem_s : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0 :=
    fun i' j' _ hfit => h_ii i' j' (by omega)
  -- 2. a location `p` at depth `i_s + W` in that triangle with value `d ≥ d_s`
  have hfundo_eq : i_s + len_s - 1 = R m := by omega
  obtain ⟨jp, hnt_p, hd_p, _⟩ :=
    coarse_monotonicity e i_s j_s len_s D_s L hL htri_le hsem_s
      (i_s + len_s - 1) j_s d_s (i_s + W) j_s (by omega)
      (inTriangle_bottom (by omega)) (by rw [hfundo_eq]; exact hval_fundo)
      (by unfold InTriangle; omega) (by omega) (le_refl j_s) (by omega)
  -- 3. a tower of complexity `D_s` in the subtriangle with top `(i_s, jp) + [W + 1]` and bottom `(i_s + W, jp)`
  have hsub_in : ∀ i j, InTriangle i_s jp (W + 1) i j → InTriangle i_s j_s len_s i j := by
    intro i j ⟨a, b, c⟩
    unfold InTriangle
    have := hnt_p.2.1; have := hnt_p.2.2; omega
  have hfundo_p : 2 ≤ val e (i_s + (W + 1) - 1) jp := by
    rw [show i_s + (W + 1) - 1 = i_s + W by omega]
    have : 1 ≤ 2 ^ (M - m) := Nat.one_le_pow _ 2 (by norm_num); omega
  obtain ⟨T, hT_at, hT_d0⟩ :=
    exists_attained_tower e i_s jp (W + 1) D_s (by omega)
      (fun i j hij => htri_le i j (hsub_in i j hij)) hfundo_p
  -- 4. pigeonhole: some triangle of the tower has side length `> 6 * L * 4^M`
  have hsum_L : ∑ s : Fin T.k, T.len s = W + 1 := Tower.sum_len T
  have hTk_le : T.k ≤ 2 ^ M := by
    have h1 := Tower.height_le T
    have h2 : d_s ≤ T.d ⟨0, T.hk⟩ := by
      rw [hT_d0, show i_s + (W + 1) - 1 = i_s + W by omega]; exact hd_p
    omega
  have hex_big : ∃ s : Fin T.k, 6 * L * 4 ^ M < T.len s := by
    by_contra hno
    push Not at hno
    have hsum_le : ∑ s : Fin T.k, T.len s ≤ T.k * (6 * L * 4 ^ M) := by
      calc ∑ s : Fin T.k, T.len s
          ≤ ∑ _s : Fin T.k, (6 * L * 4 ^ M) := Finset.sum_le_sum (fun s _ => hno s)
        _ = T.k * (6 * L * 4 ^ M) := by simp
    have hprod : T.k * (6 * L * 4 ^ M) ≤ 6 * L * 8 ^ M := by
      have h8 : 2 ^ M * 4 ^ M = 8 ^ M := by rw [← mul_pow]; norm_num
      calc T.k * (6 * L * 4 ^ M)
          ≤ 2 ^ M * (6 * L * 4 ^ M) := Nat.mul_le_mul_right _ hTk_le
        _ = 6 * L * (2 ^ M * 4 ^ M) := by ring
        _ = 6 * L * 8 ^ M := by rw [h8]
    omega
  obtain ⟨s, hs_big⟩ := hex_big
  -- 5. extend the top of triangle `s` to a good block and apply Lemma 5.8
  have hds_ge : d_s ≤ T.d s := by
    have hmono := T.d_mono.monotone (show (⟨0, T.hk⟩ : Fin T.k) ≤ s by change 0 ≤ s.val; omega)
    rw [hT_d0, show i_s + (W + 1) - 1 = i_s + W by omega] at hmono
    omega
  obtain ⟨h0, hh0, hd0⟩ := (hT_at s).2
  have hnt_s0 : InTriangle i_s j_s len_s (T.depth s) (T.left s + h0) :=
    hsub_in _ _ (by
      obtain ⟨a, b, c⟩ := T.inside s
      unfold InTriangle; omega)
  obtain ⟨jB, lenB, hjB_le, hlenB_gt, hB⟩ :=
    extend_goodBlock e i_s j_s len_s d_s D_s (T.depth s) (T.left s + h0) (T.d s)
      hds_ge (T.d_le s) hnt_s0 hd0
  -- the good block `B` contains the whole top of `s` (by maximality), so `lenB ≥ T.len s > 6 * L * 4^M`
  have hjB_le_topJ : jB ≤ T.left s := by
    by_contra hgt_j
    rcases hB.2.2.2.2.2.2.2.1 with hjs | ⟨hn0, hnd⟩
    · have := (T.inside s).2.1; have := hnt_p.2.1; omega
    · have := (hT_at s).1 (jB - 1 - T.left s) (by omega)
      rw [show T.left s + (jB - 1 - T.left s) = jB - 1 by omega] at this
      rcases this with h0' | hd'
      · exact hn0 h0'
      · exact hnd hd'
  have htop_le_endB : T.left s + T.len s ≤ jB + lenB := by
    by_contra hlt_e
    rcases hB.2.2.2.2.2.2.2.2 with hlim | ⟨hn0, hnd⟩
    · obtain ⟨_, _, hc⟩ := T.inside s; have := hnt_p.2.2; omega
    · have := (hT_at s).1 (jB + lenB - T.left s) (by omega)
      rw [show T.left s + (jB + lenB - T.left s) = jB + lenB by omega] at this
      rcases this with h0' | hd'
      · exact hn0 h0'
      · exact hnd hd'
  have hlenB_big : 6 * L * 4 ^ M < lenB := by omega
  have hhuge := (goodBlock_small_or_huge e i_s j_s len_s d_s D_s L M
    hL hM (by omega) h2ds hDs_le_2M hdiff_lt htri_le hsem_s
    (by rw [hfundo_eq]; exact hval_fundo) (by omega)
    (T.depth s) jB lenB (T.d s) hB).resolve_left (by omega)
  -- 6. contradiction with hypothesis (iii)
  have hI_s_le_2 : T.depth s ≤ R (m - 1) + S m := by
    obtain ⟨_, _, hc⟩ := T.inside s
    have := T.len_pos s; have := (T.inside s).2.1; omega
  have hlenB_ge : K m ≤ lenB := by
    have h55 : 5 * L * 2 ^ M + 5 * L * 2 ^ M = 10 * L * 2 ^ M := by ring
    have := hhuge.1; have := hhuge.2; omega
  obtain ⟨_, _, _, ⟨_, hBb, _⟩, hBfit, hBzd, _, _, _⟩ := hB
  obtain ⟨h, hh, hne0, hned⟩ := h_iii m (T.d s) (T.depth s) jB lenB
    hm1 hmM (by omega) (T.d_le s) hI_s_le_2 hlenB_ge
    (by omega) (by omega)
  rcases hBzd h hh with h0' | hd'
  · exact hne0 h0'
  · exact hned hd'

/-- CHT Theorem 1.6 with scale-dependent windows. At scale {lit}`m` the entries of the large
triangle are at most {lit}`D = 2^(M - m + 1)`, a tower there has at most {lit}`D/2` floors, and
Lemma 5.8 applies with {lit}`D` in place of {lit}`2^M`. So the tower window only needs
{lit}`S m ≥ 3 * L * 8^(M - m + 1)` and the margin is {lit}`10 * L * 2^(M - m + 1)`, both
shrinking with {lit}`m`. Hypotheses (i)–(iii) are those of {lit}`deterministic_criterion_gen`. -/
theorem deterministic_criterion_scaled (e : ℕ → ℕ) (M L N N' : ℕ) (R S K : ℕ → ℕ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN' : N' < N)
    (hS : ∀ m, 1 ≤ m → m ≤ M → 3 * L * 8 ^ (M - m + 1) ≤ S m)
    (hstep : ∀ m, 1 ≤ m → m ≤ M → R (m - 1) + S m + K m + 10 * L * 2 ^ (M - m + 1) ≤ R m)
    (hbig : 2 ^ M * (2 * L + 1) < N - N' - R M)
    (h_i : ∀ j < N, val e 0 j ≤ 2 ^ M)
    (h_ii : ∀ i j, j + i + L ≤ N → ∃ h < L, val e i (j + h) ≠ 0)
    (h_iii : ∀ m d i j k,
      1 ≤ m → m ≤ M → 2 ^ (M - m) < d → d ≤ 2 ^ (M - m + 1) →
      i ≤ R (m - 1) + S m → K m ≤ k →
      N' ≤ j → j + i + k ≤ N →
      ∃ h < k, val e i (j + h) ≠ 0 ∧ val e i (j + h) ≠ d) :
    val e (N - 1) 0 ≤ 1 := by
  by_contra hgt
  have hfundo : 2 ≤ val e (N - 1) 0 := by omega
  obtain ⟨m, j_s, d_s, hm1, hmM, hj_s1, hj_s2, hd_s_gt, hd_s_le, htri_le, hval_fundo⟩ :=
    large_triangle e M L N N' R hM hL hN'
      (fun m hm hmM => by have := hstep m hm hmM; omega) hbig h_i h_ii hfundo
  set i_s := R (m - 1)
  set len_s := R m - R (m - 1) + 1
  set Y := M - m + 1 with hY
  set D_s := 2 ^ Y
  set W := S m
  have hRm_step : R (m - 1) + W + K m + 10 * L * 2 ^ Y ≤ R m := hstep m hm1 hmM
  have hW_big : 3 * L * 8 ^ Y ≤ W := hS m hm1 hmM
  have hY1 : 1 ≤ Y := by omega
  have hDs2 : D_s = 2 * 2 ^ (M - m) := by
    show 2 ^ (M - m + 1) = 2 * 2 ^ (M - m); rw [pow_succ, mul_comm]
  have h2ds : D_s < 2 * d_s := by omega
  have hdiff_lt : 2 * (D_s - d_s + 1) ≤ 2 ^ Y := by omega
  have hsem_s : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0 :=
    fun i' j' _ hfit => h_ii i' j' (by omega)
  have hfundo_eq : i_s + len_s - 1 = R m := by omega
  obtain ⟨jp, hnt_p, hd_p, _⟩ :=
    coarse_monotonicity e i_s j_s len_s D_s L hL htri_le hsem_s
      (i_s + len_s - 1) j_s d_s (i_s + W) j_s (by omega)
      (inTriangle_bottom (by omega)) (by rw [hfundo_eq]; exact hval_fundo)
      (by unfold InTriangle; omega) (by omega) (le_refl j_s) (by omega)
  have hsub_in : ∀ i j, InTriangle i_s jp (W + 1) i j → InTriangle i_s j_s len_s i j := by
    intro i j ⟨a, b, c⟩
    unfold InTriangle
    have := hnt_p.2.1; have := hnt_p.2.2; omega
  have hfundo_p : 2 ≤ val e (i_s + (W + 1) - 1) jp := by
    rw [show i_s + (W + 1) - 1 = i_s + W by omega]
    have : 1 ≤ 2 ^ (M - m) := Nat.one_le_pow _ 2 (by norm_num); omega
  obtain ⟨T, hT_at, hT_d0⟩ :=
    exists_attained_tower e i_s jp (W + 1) D_s (by omega)
      (fun i j hij => htri_le i j (hsub_in i j hij)) hfundo_p
  have hsum_L : ∑ s : Fin T.k, T.len s = W + 1 := Tower.sum_len T
  -- a tower at scale `m` has at most `D_s - d_s + 1 ≤ 2^(M - m)` floors
  have hTk_le : T.k ≤ 2 ^ (M - m) := by
    have h1 := Tower.height_le T
    have h2 : d_s ≤ T.d ⟨0, T.hk⟩ := by
      rw [hT_d0, show i_s + (W + 1) - 1 = i_s + W by omega]; exact hd_p
    omega
  have hex_big : ∃ s : Fin T.k, 6 * L * 4 ^ Y < T.len s := by
    by_contra hno
    push Not at hno
    have hsum_le : ∑ s : Fin T.k, T.len s ≤ T.k * (6 * L * 4 ^ Y) := by
      calc ∑ s : Fin T.k, T.len s
          ≤ ∑ _s : Fin T.k, (6 * L * 4 ^ Y) := Finset.sum_le_sum (fun s _ => hno s)
        _ = T.k * (6 * L * 4 ^ Y) := by simp
    have hprod : T.k * (6 * L * 4 ^ Y) ≤ 3 * L * 8 ^ Y := by
      have h8 : 2 ^ Y * 4 ^ Y = 8 ^ Y := by rw [← mul_pow]; norm_num
      calc T.k * (6 * L * 4 ^ Y)
          ≤ 2 ^ (M - m) * (6 * L * 4 ^ Y) := Nat.mul_le_mul_right _ hTk_le
        _ = 3 * L * ((2 * 2 ^ (M - m)) * 4 ^ Y) := by ring
        _ = 3 * L * 8 ^ Y := by rw [← hDs2, ← h8]
    omega
  obtain ⟨s, hs_big⟩ := hex_big
  have hds_ge : d_s ≤ T.d s := by
    have hmono := T.d_mono.monotone (show (⟨0, T.hk⟩ : Fin T.k) ≤ s by change 0 ≤ s.val; omega)
    rw [hT_d0, show i_s + (W + 1) - 1 = i_s + W by omega] at hmono
    omega
  obtain ⟨h0, hh0, hd0⟩ := (hT_at s).2
  have hnt_s0 : InTriangle i_s j_s len_s (T.depth s) (T.left s + h0) :=
    hsub_in _ _ (by
      obtain ⟨a, b, c⟩ := T.inside s
      unfold InTriangle; omega)
  obtain ⟨jB, lenB, hjB_le, hlenB_gt, hB⟩ :=
    extend_goodBlock e i_s j_s len_s d_s D_s (T.depth s) (T.left s + h0) (T.d s)
      hds_ge (T.d_le s) hnt_s0 hd0
  have hjB_le_topJ : jB ≤ T.left s := by
    by_contra hgt_j
    rcases hB.2.2.2.2.2.2.2.1 with hjs | ⟨hn0, hnd⟩
    · have := (T.inside s).2.1; have := hnt_p.2.1; omega
    · have := (hT_at s).1 (jB - 1 - T.left s) (by omega)
      rw [show T.left s + (jB - 1 - T.left s) = jB - 1 by omega] at this
      rcases this with h0' | hd'
      · exact hn0 h0'
      · exact hnd hd'
  have htop_le_endB : T.left s + T.len s ≤ jB + lenB := by
    by_contra hlt_e
    rcases hB.2.2.2.2.2.2.2.2 with hlim | ⟨hn0, hnd⟩
    · obtain ⟨_, _, hc⟩ := T.inside s; have := hnt_p.2.2; omega
    · have := (hT_at s).1 (jB + lenB - T.left s) (by omega)
      rw [show T.left s + (jB + lenB - T.left s) = jB + lenB by omega] at this
      rcases this with h0' | hd'
      · exact hn0 h0'
      · exact hnd hd'
  have hlenB_big : 6 * L * 4 ^ Y < lenB := by omega
  have hhuge := (goodBlock_small_or_huge e i_s j_s len_s d_s D_s L Y
    hL hY1 (by omega) h2ds le_rfl hdiff_lt htri_le hsem_s
    (by rw [hfundo_eq]; exact hval_fundo) (by omega)
    (T.depth s) jB lenB (T.d s) hB).resolve_left (by omega)
  have hI_s_le_2 : T.depth s ≤ R (m - 1) + S m := by
    obtain ⟨_, _, hc⟩ := T.inside s
    have := T.len_pos s; have := (T.inside s).2.1; omega
  have hlenB_ge : K m ≤ lenB := by
    have h55 : 5 * L * 2 ^ Y + 5 * L * 2 ^ Y = 10 * L * 2 ^ Y := by ring
    have := hhuge.1; have := hhuge.2; omega
  obtain ⟨_, _, _, ⟨_, hBb, _⟩, hBfit, hBzd, _, _, _⟩ := hB
  obtain ⟨h, hh, hne0, hned⟩ := h_iii m (T.d s) (T.depth s) jB lenB
    hm1 hmM (by omega) (T.d_le s) hI_s_le_2 hlenB_ge
    (by omega) (by omega)
  rcases hBzd h hh with h0' | hd'
  · exact hne0 h0'
  · exact hned hd'

/-- The tower window at floor count {lit}`Z` for {lit}`deterministic_criterion_sharp`:
{lit}`Z` floors, each at most the threshold {lit}`Z * ((3 * L + 2) * Z + L) + L` of
{lit}`goodBlock_small_or_huge_sharp`. -/
def sharpWindow (L Z : ℕ) : ℕ := Z * (Z * ((3 * L + 2) * Z + L) + L)

/-- CHT Theorem 1.6 with scale-dependent windows and the sharper Lemma 5.8. With
{lit}`Z = 2^(M - m)` the floor count at scale {lit}`m`, suppose
{lit}`S m ≥ sharpWindow L Z = (3 * L + 2) * Z^3 + L * Z^2 + L * Z` and
{lit}`R (m - 1) + S m + K m + 2 * ((2 * L + 1) * Z) ≤ R m` for {lit}`1 ≤ m ≤ M`. The leading
term {lit}`(3 * L + 2) / 8 * 8^(M - m + 1)` replaces {lit}`3 * L * 8^(M - m + 1)` in
{lit}`deterministic_criterion_scaled`, and the margin {lit}`(2 * L + 1) * 2^(M - m + 1)` replaces
{lit}`10 * L * 2^(M - m + 1)`. Hypotheses (i)–(iii) are those of
{lit}`deterministic_criterion_gen`. -/
theorem deterministic_criterion_sharp (e : ℕ → ℕ) (M L N N' : ℕ) (R S K : ℕ → ℕ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN' : N' < N)
    (hS : ∀ m, 1 ≤ m → m ≤ M → sharpWindow L (2 ^ (M - m)) ≤ S m)
    (hstep : ∀ m, 1 ≤ m → m ≤ M →
      R (m - 1) + S m + K m + 2 * ((2 * L + 1) * 2 ^ (M - m)) ≤ R m)
    (hbig : 2 ^ M * (2 * L + 1) < N - N' - R M)
    (h_i : ∀ j < N, val e 0 j ≤ 2 ^ M)
    (h_ii : ∀ i j, j + i + L ≤ N → ∃ h < L, val e i (j + h) ≠ 0)
    (h_iii : ∀ m d i j k,
      1 ≤ m → m ≤ M → 2 ^ (M - m) < d → d ≤ 2 ^ (M - m + 1) →
      i ≤ R (m - 1) + S m → K m ≤ k →
      N' ≤ j → j + i + k ≤ N →
      ∃ h < k, val e i (j + h) ≠ 0 ∧ val e i (j + h) ≠ d) :
    val e (N - 1) 0 ≤ 1 := by
  by_contra hgt
  have hfundo : 2 ≤ val e (N - 1) 0 := by omega
  obtain ⟨m, j_s, d_s, hm1, hmM, hj_s1, hj_s2, hd_s_gt, hd_s_le, htri_le, hval_fundo⟩ :=
    large_triangle e M L N N' R hM hL hN'
      (fun m hm hmM => by have := hstep m hm hmM; omega) hbig h_i h_ii hfundo
  set i_s := R (m - 1)
  set len_s := R m - R (m - 1) + 1
  set Z := 2 ^ (M - m) with hZdef
  set D_s := 2 ^ (M - m + 1)
  set W := S m
  set thr := Z * ((3 * L + 2) * Z + L) + L with hthr
  have hRm_step : R (m - 1) + W + K m + 2 * ((2 * L + 1) * Z) ≤ R m := hstep m hm1 hmM
  have hW_big : Z * thr ≤ W := hS m hm1 hmM
  have hZ1 : 1 ≤ Z := Nat.one_le_two_pow
  have hDs2 : D_s = 2 * Z := by
    show 2 ^ (M - m + 1) = 2 * 2 ^ (M - m); rw [pow_succ, mul_comm]
  have h2ds : D_s < 2 * d_s := by omega
  have hdiff : D_s - d_s + 1 ≤ Z := by omega
  have hsem_s : ∀ i' j', InTriangle i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, val e i' (j' + h) ≠ 0 :=
    fun i' j' _ hfit => h_ii i' j' (by omega)
  have hfundo_eq : i_s + len_s - 1 = R m := by omega
  obtain ⟨jp, hnt_p, hd_p, _⟩ :=
    coarse_monotonicity e i_s j_s len_s D_s L hL htri_le hsem_s
      (i_s + len_s - 1) j_s d_s (i_s + W) j_s (by omega)
      (inTriangle_bottom (by omega)) (by rw [hfundo_eq]; exact hval_fundo)
      (by unfold InTriangle; omega) (by omega) (le_refl j_s) (by omega)
  have hsub_in : ∀ i j, InTriangle i_s jp (W + 1) i j → InTriangle i_s j_s len_s i j := by
    intro i j ⟨a, b, c⟩
    unfold InTriangle
    have := hnt_p.2.1; have := hnt_p.2.2; omega
  have hfundo_p : 2 ≤ val e (i_s + (W + 1) - 1) jp := by
    rw [show i_s + (W + 1) - 1 = i_s + W by omega]
    omega
  obtain ⟨T, hT_at, hT_d0⟩ :=
    exists_attained_tower e i_s jp (W + 1) D_s (by omega)
      (fun i j hij => htri_le i j (hsub_in i j hij)) hfundo_p
  have hsum_L : ∑ s : Fin T.k, T.len s = W + 1 := Tower.sum_len T
  have hTk_le : T.k ≤ Z := by
    have h1 := Tower.height_le T
    have h2 : d_s ≤ T.d ⟨0, T.hk⟩ := by
      rw [hT_d0, show i_s + (W + 1) - 1 = i_s + W by omega]; exact hd_p
    omega
  have hex_big : ∃ s : Fin T.k, thr < T.len s := by
    by_contra hno
    push Not at hno
    have hsum_le : ∑ s : Fin T.k, T.len s ≤ T.k * thr := by
      calc ∑ s : Fin T.k, T.len s
          ≤ ∑ _s : Fin T.k, thr := Finset.sum_le_sum (fun s _ => hno s)
        _ = T.k * thr := by simp
    have hprod : T.k * thr ≤ Z * thr := Nat.mul_le_mul_right _ hTk_le
    omega
  obtain ⟨s, hs_big⟩ := hex_big
  have hds_ge : d_s ≤ T.d s := by
    have hmono := T.d_mono.monotone (show (⟨0, T.hk⟩ : Fin T.k) ≤ s by change 0 ≤ s.val; omega)
    rw [hT_d0, show i_s + (W + 1) - 1 = i_s + W by omega] at hmono
    omega
  obtain ⟨h0, hh0, hd0⟩ := (hT_at s).2
  have hnt_s0 : InTriangle i_s j_s len_s (T.depth s) (T.left s + h0) :=
    hsub_in _ _ (by
      obtain ⟨a, b, c⟩ := T.inside s
      unfold InTriangle; omega)
  obtain ⟨jB, lenB, hjB_le, hlenB_gt, hB⟩ :=
    extend_goodBlock e i_s j_s len_s d_s D_s (T.depth s) (T.left s + h0) (T.d s)
      hds_ge (T.d_le s) hnt_s0 hd0
  have hjB_le_topJ : jB ≤ T.left s := by
    by_contra hgt_j
    rcases hB.2.2.2.2.2.2.2.1 with hjs | ⟨hn0, hnd⟩
    · have := (T.inside s).2.1; have := hnt_p.2.1; omega
    · have := (hT_at s).1 (jB - 1 - T.left s) (by omega)
      rw [show T.left s + (jB - 1 - T.left s) = jB - 1 by omega] at this
      rcases this with h0' | hd'
      · exact hn0 h0'
      · exact hnd hd'
  have htop_le_endB : T.left s + T.len s ≤ jB + lenB := by
    by_contra hlt_e
    rcases hB.2.2.2.2.2.2.2.2 with hlim | ⟨hn0, hnd⟩
    · obtain ⟨_, _, hc⟩ := T.inside s; have := hnt_p.2.2; omega
    · have := (hT_at s).1 (jB + lenB - T.left s) (by omega)
      rw [show T.left s + (jB + lenB - T.left s) = jB + lenB by omega] at this
      rcases this with h0' | hd'
      · exact hn0 h0'
      · exact hnd hd'
  have hlenB_big : thr < lenB := by omega
  have hhuge := (goodBlock_small_or_huge_sharp e i_s j_s len_s d_s D_s L Z
    hL hZ1 (by omega) h2ds hdiff htri_le hsem_s
    (by rw [hfundo_eq]; exact hval_fundo) (by omega)
    (T.depth s) jB lenB (T.d s) hB).resolve_left (by omega)
  have hI_s_le_2 : T.depth s ≤ R (m - 1) + S m := by
    obtain ⟨_, _, hc⟩ := T.inside s
    have := T.len_pos s; have := (T.inside s).2.1; omega
  have hlenB_ge : K m ≤ lenB := by
    have := hhuge.1; have := hhuge.2; omega
  obtain ⟨_, _, _, ⟨_, hBb, _⟩, hBfit, hBzd, _, _, _⟩ := hB
  obtain ⟨h, hh, hne0, hned⟩ := h_iii m (T.d s) (T.depth s) jB lenB
    hm1 hmM (by omega) (T.d_le s) hI_s_le_2 hlenB_ge
    (by omega) (by omega)
  rcases hBzd h hh with h0' | hd'
  · exact hne0 h0'
  · exact hned hd'

/-- The scales grow: {lit}`R 0 ≤ R m` for {lit}`m ≤ M`. -/
theorem scale_ge_zero (R : ℕ → ℕ) (M : ℕ)
    (hRstep : ∀ m, 1 ≤ m → m ≤ M → 4 * R (m - 1) ≤ R m) :
    ∀ m ≤ M, R 0 ≤ R m := by
  intro m
  induction m with
  | zero => intro _; exact le_rfl
  | succ m ih =>
    intro hm
    have := hRstep (m + 1) (by omega) hm
    have := ih (by omega)
    simp only [Nat.add_sub_cancel] at *
    omega

/-- CHT Theorem 1.6, the deterministic criterion, in the paper's form. Suppose the parameters
satisfy {lit}`R 0 ≥ 6 * L * 8^M`, {lit}`R m ≥ 4 * R (m - 1)` and {lit}`2 * R M < N - N'`, and the
entries {lit}`e 0, …, e (N - 1)` satisfy:
- (i) {lit}`e j ≤ 2^M` for every {lit}`j < N`;
- (ii) no row of the triangle over them holds {lit}`L` zeros in a row;
- (iii) no block from column {lit}`N'` on, at depth at most {lit}`2 * R (m - 1)` and of length at
  least {lit}`R m - 3 * R (m - 1)`, is valued in {lit}`{0, d}` with
  {lit}`2^(M - m) < d ≤ 2^(M - m + 1)`, for {lit}`1 ≤ m ≤ M`.

Then the bottom entry {lit}`val e (N - 1) 0` is 0 or 1.

The paper requires {lit}`R 0 ≥ 100 * L * 8^M`; Arzeno's proof uses the same constant, and
guido-91's proves the result with {lit}`17`. The constant {lit}`6` comes from the sharper count in
{lit}`goodBlock_small_or_huge`. This is {lit}`deterministic_criterion_gen` with
{lit}`S m = R (m - 1)` and {lit}`K m = R m - 3 * R (m - 1)`. -/
theorem deterministic_criterion (e : ℕ → ℕ) (M L N N' : ℕ) (R : ℕ → ℕ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN' : N' < N)
    (hR0 : 6 * L * 8 ^ M ≤ R 0)
    (hRstep : ∀ m, 1 ≤ m → m ≤ M → 4 * R (m - 1) ≤ R m)
    (hRM : 2 * R M < N - N')
    (h_i : ∀ j < N, val e 0 j ≤ 2 ^ M)
    (h_ii : ∀ i j, j + i + L ≤ N → ∃ h < L, val e i (j + h) ≠ 0)
    (h_iii : ∀ m d i j k,
      1 ≤ m → m ≤ M → 2 ^ (M - m) < d → d ≤ 2 ^ (M - m + 1) →
      i ≤ 2 * R (m - 1) → R m - 3 * R (m - 1) ≤ k →
      N' ≤ j → j + i + k ≤ N →
      ∃ h < k, val e i (j + h) ≠ 0 ∧ val e i (j + h) ≠ d) :
    val e (N - 1) 0 ≤ 1 := by
  have hmono := scale_ge_zero R M hRstep
  -- `8^M = 2^M * 4^M ≥ 2 * 2^M`, so `6 * L * 8^M ≥ 12 * L * 2^M`
  have h10 : 10 * L * 2 ^ M + 2 * L * 2 ^ M ≤ 6 * L * 8 ^ M := by
    have h4 : 2 ≤ 4 ^ M := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hM :
      4 ^ 1 ≤ 4 ^ M)
    have h8 : 8 ^ M = 2 ^ M * 4 ^ M := by rw [← mul_pow]; norm_num
    calc 10 * L * 2 ^ M + 2 * L * 2 ^ M = 6 * L * (2 ^ M * 2) := by ring
      _ ≤ 6 * L * (2 ^ M * 4 ^ M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
      _ = 6 * L * 8 ^ M := by rw [h8]
  have hpos : 1 ≤ L * 2 ^ M := Nat.mul_pos hL (Nat.one_le_two_pow)
  refine deterministic_criterion_gen e M L N N' R (fun m => R (m - 1))
    (fun m => R m - 3 * R (m - 1)) hM hL hN'
    (fun m hm hmM => le_trans hR0 (hmono (m - 1) (by omega)))
    (fun m hm hmM => ?_) ?_ h_i h_ii
    (fun m d i j k hm hmM hd1 hd2 hi hk hj hjk =>
      h_iii m d i j k hm hmM hd1 hd2 (by omega) hk hj hjk)
  · have := hRstep m hm hmM
    have := hmono (m - 1) (by omega)
    have h2 : 10 * L * 2 ^ M = 10 * (L * 2 ^ M) := by ring
    have h3 : 2 * L * 2 ^ M = 2 * (L * 2 ^ M) := by ring
    omega
  · have := hmono M le_rfl
    have h1 : 2 ^ M * (2 * L + 1) = 2 * (L * 2 ^ M) + 2 ^ M := by ring
    have h2 : 10 * L * 2 ^ M = 10 * (L * 2 ^ M) := by ring
    have h3 : 2 * L * 2 ^ M = 2 * (L * 2 ^ M) := by ring
    have : 2 ^ M ≤ L * 2 ^ M := Nat.le_mul_of_pos_left _ hL
    omega

/-! ### The sharper margin, scale-free

{lit}`deterministic_criterion` spends the window of {lit}`goodBlock_small_or_huge`; the same
argument over {lit}`goodBlock_small_or_huge_sharp` needs only {lit}`sharpWindow`. -/

/-- {lit}`sharpWindow` is monotone in the floor count. -/
theorem sharpWindow_mono (L : ℕ) {Z Z' : ℕ} (h : Z ≤ Z') :
    sharpWindow L Z ≤ sharpWindow L Z' := by
  unfold sharpWindow
  gcongr

/-- The margin {lit}`2 * ((2 * L + 1) * Z)` a scale spends is below the window
{lit}`sharpWindow L Z` the same scale already needs, so one bound on {lit}`R 0` covers both. -/
theorem margin_le_sharpWindow (L : ℕ) {Z : ℕ} (hZ : 1 ≤ Z) :
    (4 * L + 2) * Z ≤ sharpWindow L Z := by
  unfold sharpWindow
  have h1 : 4 * L + 2 ≤ Z * ((3 * L + 2) * Z + L) + L := by
    have h2 : 1 * ((3 * L + 2) * 1 + L) + L ≤ Z * ((3 * L + 2) * Z + L) + L := by gcongr
    omega
  calc (4 * L + 2) * Z = Z * (4 * L + 2) := by ring
    _ ≤ Z * (Z * ((3 * L + 2) * Z + L) + L) := Nat.mul_le_mul_left _ h1

/-- The sharp window is below the window behind the constant 6: with {lit}`Y = 2^(M-1)` the
window is at most {lit}`(5 * L + 2) * Y^3`, and {lit}`5 * L + 2 ≤ 48 * L` once {lit}`1 ≤ L`. So
{lit}`deterministic_criterion_sharp_scalefree` applies whenever {lit}`deterministic_criterion`
does, with room to spare. -/
theorem sharpWindow_le_six (L M : ℕ) (hM : 1 ≤ M) (hL : 1 ≤ L) :
    sharpWindow L (2 ^ (M - 1)) ≤ 6 * L * 8 ^ M := by
  set Y := 2 ^ (M - 1) with hY
  have hY1 : 1 ≤ Y := Nat.one_le_two_pow
  have hcube : Y * (Y * Y) = 8 ^ (M - 1) := by
    rw [hY, ← pow_add, ← pow_add, show M - 1 + (M - 1 + (M - 1)) = 3 * (M - 1) by ring,
      pow_mul]
    norm_num
  have h8 : 8 ^ M = 8 * (Y * (Y * Y)) := by
    rw [hcube]
    conv_lhs => rw [show M = (M - 1) + 1 by omega]
    rw [pow_succ]; ring
  -- `Y` and `Y^2` are below `Y^3`, so the window is below `(5 * L + 2) * Y^3`.
  have hsq : Y * Y ≤ Y * (Y * Y) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hY1)
  have hlin : Y ≤ Y * (Y * Y) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hY1 hY1)
  calc sharpWindow L Y
      = (3 * L + 2) * (Y * (Y * Y)) + L * (Y * Y) + L * Y := by unfold sharpWindow; ring
    _ ≤ (3 * L + 2) * (Y * (Y * Y)) + L * (Y * (Y * Y)) + L * (Y * (Y * Y)) := by gcongr
    _ = (5 * L + 2) * (Y * (Y * Y)) := by ring
    _ ≤ (48 * L) * (Y * (Y * Y)) := Nat.mul_le_mul_right _ (by omega)
    _ = 6 * L * (8 * (Y * (Y * Y))) := by ring
    _ = 6 * L * 8 ^ M := by rw [h8]

/-- CHT Theorem 1.6 in the scale-free form of {lit}`deterministic_criterion`, with the sharper
Lemma 5.8. The hypotheses are exactly those of {lit}`deterministic_criterion` with the one bound
{lit}`6 * L * 8^M ≤ R 0` replaced by {lit}`sharpWindow L (2^(M-1)) ≤ R 0`, that is
{lit}`(3 * L + 2) * 8^(M-1) + L * 4^(M-1) + L * 2^(M-1)`. Its leading term is
{lit}`(3 * L + 2) / 8 * 8^M` against {lit}`6 * L * 8^M`: smaller by a factor approaching 16 as
{lit}`L` grows.

This is {lit}`deterministic_criterion_sharp` with {lit}`S m = R (m - 1)` and
{lit}`K m = R m - 3 * R (m - 1)`, the substitution {lit}`deterministic_criterion` makes into
{lit}`deterministic_criterion_gen`. -/
theorem deterministic_criterion_sharp_scalefree (e : ℕ → ℕ) (M L N N' : ℕ) (R : ℕ → ℕ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN' : N' < N)
    (hR0 : sharpWindow L (2 ^ (M - 1)) ≤ R 0)
    (hRstep : ∀ m, 1 ≤ m → m ≤ M → 4 * R (m - 1) ≤ R m)
    (hRM : 2 * R M < N - N')
    (h_i : ∀ j < N, val e 0 j ≤ 2 ^ M)
    (h_ii : ∀ i j, j + i + L ≤ N → ∃ h < L, val e i (j + h) ≠ 0)
    (h_iii : ∀ m d i j k,
      1 ≤ m → m ≤ M → 2 ^ (M - m) < d → d ≤ 2 ^ (M - m + 1) →
      i ≤ 2 * R (m - 1) → R m - 3 * R (m - 1) ≤ k →
      N' ≤ j → j + i + k ≤ N →
      ∃ h < k, val e i (j + h) ≠ 0 ∧ val e i (j + h) ≠ d) :
    val e (N - 1) 0 ≤ 1 := by
  have hmono := scale_ge_zero R M hRstep
  -- Each scale's window sits below `R 0`, hence below `R (m - 1)`.
  have hwin : ∀ m, 1 ≤ m → m ≤ M → sharpWindow L (2 ^ (M - m)) ≤ R (m - 1) := fun m hm hmM =>
    le_trans (le_trans (sharpWindow_mono L
      (Nat.pow_le_pow_right (by norm_num) (by omega : M - m ≤ M - 1))) hR0)
      (hmono (m - 1) (by omega))
  -- So does each scale's margin.
  have hmar : ∀ m, 1 ≤ m → m ≤ M → (4 * L + 2) * 2 ^ (M - m) ≤ R (m - 1) := fun m hm hmM =>
    le_trans (margin_le_sharpWindow L Nat.one_le_two_pow) (hwin m hm hmM)
  have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hbound : 2 ^ M * (2 * L + 1) ≤ R M := by
    have h3 : 2 ^ M * (2 * L + 1) = (4 * L + 2) * 2 ^ (M - 1) := by rw [hpow]; ring
    rw [h3]
    exact le_trans (le_trans (margin_le_sharpWindow L Nat.one_le_two_pow) hR0) (hmono M le_rfl)
  refine deterministic_criterion_sharp e M L N N' R (fun m => R (m - 1))
    (fun m => R m - 3 * R (m - 1)) hM hL hN' hwin (fun m hm hmM => ?_) (by omega) h_i h_ii
    (fun m d i j k hm hmM hd1 hd2 hi hk hj hjk =>
      h_iii m d i j k hm hmM hd1 hd2 (by omega) hk hj hjk)
  have h1 := hRstep m hm hmM
  have h2 := hmar m hm hmM
  have h3 : 2 * ((2 * L + 1) * 2 ^ (M - m)) = (4 * L + 2) * 2 ^ (M - m) := by ring
  omega

/-- CHT Theorem 1.6 with evenly spaced scales. Write {lit}`Δ = 6 * L * 8^M + K + 10 * L * 2^M`.
Suppose {lit}`2^M * (2 * L + 1) + M * Δ < N - N'`, the entries {lit}`e 0, …, e (N - 1)` are at most
{lit}`2^M`, no row holds {lit}`L` zeros in a row, and no block from column {lit}`N'` on, at depth
at most {lit}`M * Δ` and of length at least {lit}`K`, is valued in {lit}`{0, d}` with
{lit}`2 ≤ d ≤ 2^M`. Then the bottom entry {lit}`val e (N - 1) 0` is 0 or 1.

This is {lit}`deterministic_criterion_gen` with {lit}`R m = m * Δ`, {lit}`S m = 6 * L * 8^M` and
{lit}`K m = K`. The length {lit}`N` needed is about {lit}`6 * L * M * 8^M`, where the paper's
geometric scales need about {lit}`12 * L * 32^M`. -/
theorem deterministic_criterion_uniform (e : ℕ → ℕ) (M L N N' K : ℕ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN' : N' < N)
    (hbig : 2 ^ M * (2 * L + 1) + M * (6 * L * 8 ^ M + K + 10 * L * 2 ^ M) < N - N')
    (h_i : ∀ j < N, val e 0 j ≤ 2 ^ M)
    (h_ii : ∀ i j, j + i + L ≤ N → ∃ h < L, val e i (j + h) ≠ 0)
    (h_iii : ∀ d i j k, 2 ≤ d → d ≤ 2 ^ M →
      i ≤ M * (6 * L * 8 ^ M + K + 10 * L * 2 ^ M) → K ≤ k →
      N' ≤ j → j + i + k ≤ N →
      ∃ h < k, val e i (j + h) ≠ 0 ∧ val e i (j + h) ≠ d) :
    val e (N - 1) 0 ≤ 1 := by
  set Δ := 6 * L * 8 ^ M + K + 10 * L * 2 ^ M with hΔ
  have hsucc : ∀ m, 1 ≤ m → (m - 1) * Δ + Δ = m * Δ := fun m hm => by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp [Nat.add_mul]
  refine deterministic_criterion_gen e M L N N' (fun m => m * Δ) (fun _ => 6 * L * 8 ^ M)
    (fun _ => K) hM hL hN' (fun _ _ _ => le_rfl)
    (fun m hm _ => by have := hsucc m hm; omega) (by omega) h_i h_ii
    (fun m d i j k hm hmM hd1 hd2 hi hk hj hjk => h_iii d i j k ?_ ?_ ?_ hk hj hjk)
  · have : 1 ≤ 2 ^ (M - m) := Nat.one_le_two_pow
    omega
  · exact le_trans hd2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  · have h1 := hsucc m hm
    have h2 : m * Δ ≤ M * Δ := Nat.mul_le_mul_right _ hmM
    omega

/-- The step between evenly spaced scales with the sharper Lemma 5.8: the largest window any
scale needs, {lit}`sharpWindow L (2^(M-1))`, plus the block length and the largest margin. It
replaces {lit}`6 * L * 8^M + K + 10 * L * 2^M` in {lit}`deterministic_criterion_uniform`. -/
def sharpDelta (L K M : ℕ) : ℕ :=
  sharpWindow L (2 ^ (M - 1)) + K + 2 * ((2 * L + 1) * 2 ^ (M - 1))

/-- {lit}`deterministic_criterion_uniform` with the sharper Lemma 5.8: evenly spaced scales of
step {lit}`sharpDelta L K M` in place of {lit}`6 * L * 8^M + K + 10 * L * 2^M`. Both terms fall:
the window from {lit}`6 * L * 8^M` to about {lit}`(3 * L + 2) / 8 * 8^M`, and the margin from
{lit}`10 * L * 2^M` to {lit}`(2 * L + 1) * 2^M`.

This is {lit}`deterministic_criterion_sharp` with {lit}`R m = m * Δ`,
{lit}`S m = sharpWindow L (2^(M-1))` and {lit}`K m = K`, as
{lit}`deterministic_criterion_uniform` is {lit}`deterministic_criterion_gen` with
{lit}`S m = 6 * L * 8^M`. -/
theorem deterministic_criterion_sharp_uniform (e : ℕ → ℕ) (M L N N' K : ℕ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN' : N' < N)
    (hbig : 2 ^ M * (2 * L + 1) + M * sharpDelta L K M < N - N')
    (h_i : ∀ j < N, val e 0 j ≤ 2 ^ M)
    (h_ii : ∀ i j, j + i + L ≤ N → ∃ h < L, val e i (j + h) ≠ 0)
    (h_iii : ∀ d i j k, 2 ≤ d → d ≤ 2 ^ M →
      i ≤ M * sharpDelta L K M → K ≤ k →
      N' ≤ j → j + i + k ≤ N →
      ∃ h < k, val e i (j + h) ≠ 0 ∧ val e i (j + h) ≠ d) :
    val e (N - 1) 0 ≤ 1 := by
  set Δ := sharpDelta L K M with hΔ
  have hsucc : ∀ m, 1 ≤ m → (m - 1) * Δ + Δ = m * Δ := fun m hm => by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp [Nat.add_mul]
  -- Every scale's floor count is at most the top one, `2^(M-1)`.
  have hZ : ∀ m, 1 ≤ m → (2 : ℕ) ^ (M - m) ≤ 2 ^ (M - 1) :=
    fun m hm => Nat.pow_le_pow_right (by norm_num) (by omega)
  refine deterministic_criterion_sharp e M L N N' (fun m => m * Δ)
    (fun _ => sharpWindow L (2 ^ (M - 1))) (fun _ => K) hM hL hN'
    (fun m hm _ => sharpWindow_mono L (hZ m hm)) (fun m hm _ => ?_) (by omega) h_i h_ii
    (fun m d i j k hm hmM hd1 hd2 hi hk hj hjk => h_iii d i j k ?_ ?_ ?_ hk hj hjk)
  · have h1 := hsucc m hm
    have h2 : (2 * L + 1) * 2 ^ (M - m) ≤ (2 * L + 1) * 2 ^ (M - 1) :=
      Nat.mul_le_mul_left _ (hZ m hm)
    simp only [hΔ, sharpDelta] at h1 ⊢
    omega
  · have : 1 ≤ 2 ^ (M - m) := Nat.one_le_two_pow
    omega
  · exact le_trans hd2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  · have h1 := hsucc m hm
    have h2 : m * Δ ≤ M * Δ := Nat.mul_le_mul_right _ hmM
    have h3 : sharpWindow L (2 ^ (M - 1)) ≤ Δ := by simp only [hΔ, sharpDelta]; omega
    omega

/-- Scales for {lit}`deterministic_criterion_geometric`: scale {lit}`m + 1` adds the window
{lit}`3 * L * 8^(M - m)`, the block length {lit}`K` and the margin {lit}`10 * L * 2^(M - m)`. -/
def geoScale (L K M : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => geoScale L K M m + 3 * L * 8 ^ (M - m) + K + 10 * L * 2 ^ (M - m)

/-- The scales in closed form, multiplied by 7. -/
theorem geoScale_closed (L K M : ℕ) :
    ∀ m ≤ M, 7 * geoScale L K M m + 24 * L * 8 ^ (M - m) + 140 * L * 2 ^ (M - m) =
      7 * m * K + 24 * L * 8 ^ M + 140 * L * 2 ^ M := by
  intro m
  induction m with
  | zero => intro _; simp [geoScale]
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    have e8 : 8 ^ (M - m) = 8 * 8 ^ (M - (m + 1)) := by
      rw [show M - m = M - (m + 1) + 1 by omega, pow_succ]; ring
    have e2 : 2 ^ (M - m) = 2 * 2 ^ (M - (m + 1)) := by
      rw [show M - m = M - (m + 1) + 1 by omega, pow_succ]; ring
    simp only [geoScale]
    rw [e8, e2] at h ⊢
    nlinarith [h]

/-- CHT Theorem 1.6 with geometric windows. Write
{lit}`Q = M * K + (24 * L * 8^M + 140 * L * 2^M) / 7`. Suppose {lit}`2^M * (2 * L + 1) + Q < N - N'`,
the entries {lit}`e 0, …, e (N - 1)` are at most {lit}`2^M`, no row holds {lit}`L` zeros in a row,
and no block from column {lit}`N'` on, at depth at most {lit}`Q` and of length at least {lit}`K`, is
valued in {lit}`{0, d}` with {lit}`2 ≤ d ≤ 2^M`. Then the bottom entry {lit}`val e (N - 1) 0` is 0
or 1.

This is {lit}`deterministic_criterion_scaled` with windows {lit}`3 * L * 8^(M - m + 1)`, whose sum
is less than {lit}`(24 / 7) * L * 8^M`. The length needed is about {lit}`3.43 * L * 8^M + M * K`,
where {lit}`deterministic_criterion_uniform` needs about {lit}`6 * L * M * 8^M`. -/
theorem deterministic_criterion_geometric (e : ℕ → ℕ) (M L N N' K : ℕ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN' : N' < N)
    (hbig : 2 ^ M * (2 * L + 1) + (M * K + (24 * L * 8 ^ M + 140 * L * 2 ^ M) / 7) < N - N')
    (h_i : ∀ j < N, val e 0 j ≤ 2 ^ M)
    (h_ii : ∀ i j, j + i + L ≤ N → ∃ h < L, val e i (j + h) ≠ 0)
    (h_iii : ∀ d i j k, 2 ≤ d → d ≤ 2 ^ M →
      i ≤ M * K + (24 * L * 8 ^ M + 140 * L * 2 ^ M) / 7 → K ≤ k →
      N' ≤ j → j + i + k ≤ N →
      ∃ h < k, val e i (j + h) ≠ 0 ∧ val e i (j + h) ≠ d) :
    val e (N - 1) 0 ≤ 1 := by
  set Q := M * K + (24 * L * 8 ^ M + 140 * L * 2 ^ M) / 7 with hQ
  -- the scales are increasing and the last one is at most `Q`
  have hmono : ∀ a b, a ≤ b → geoScale L K M a ≤ geoScale L K M b := by
    intro a b hab
    induction b with
    | zero => rw [show a = 0 by omega]
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with h | h
      · rw [h]
      · have := ih (by omega); simp only [geoScale]; omega
  have hlast : geoScale L K M M ≤ Q := by
    have h := geoScale_closed L K M M le_rfl
    rw [Nat.sub_self, pow_zero, pow_zero] at h
    rw [hQ, Nat.le_iff_lt_add_one]
    have : 7 * geoScale L K M M + 7 * 1 ≤ 7 * (M * K) + (24 * L * 8 ^ M + 140 * L * 2 ^ M) := by
      have : 7 * M * K = 7 * (M * K) := by ring
      omega
    have hdiv := Nat.div_add_mod (24 * L * 8 ^ M + 140 * L * 2 ^ M) 7
    have hmod := Nat.mod_lt (24 * L * 8 ^ M + 140 * L * 2 ^ M) (show 0 < 7 by norm_num)
    omega
  refine deterministic_criterion_scaled e M L N N' (geoScale L K M)
    (fun m => 3 * L * 8 ^ (M - m + 1)) (fun _ => K) hM hL hN' (fun _ _ _ => le_rfl)
    (fun m hm hmM => ?_) (by omega) h_i h_ii
    (fun m d i j k hm hmM hd1 hd2 hi hk hj hjk => h_iii d i j k ?_ ?_ ?_ hk hj hjk)
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [show n + 1 - 1 = n by omega, show M - (n + 1) + 1 = M - n by omega]
    simp only [geoScale]; omega
  · have : 1 ≤ 2 ^ (M - m) := Nat.one_le_two_pow
    omega
  · exact le_trans hd2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h1 : geoScale L K M (n + 1) =
        geoScale L K M n + 3 * L * 8 ^ (M - n) + K + 10 * L * 2 ^ (M - n) := rfl
    have h2 := hmono (n + 1) M hmM
    rw [show n + 1 - 1 = n by omega, show M - (n + 1) + 1 = M - n by omega] at hi
    omega

/-- Scales for {lit}`deterministic_criterion_sharp_geometric`: scale {lit}`m + 1`, with floor count
{lit}`Z = 2^(M - (m + 1))`, adds the window {lit}`sharpWindow L Z`, the block length {lit}`K` and
the margin {lit}`2 * ((2 * L + 1) * Z)`. -/
def sharpScale (L K M : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sharpScale L K M m + sharpWindow L (2 ^ (M - (m + 1))) + K +
      2 * ((2 * L + 1) * 2 ^ (M - (m + 1)))

/-- The sharp scales in closed form, multiplied by 21. -/
theorem sharpScale_closed (L K M : ℕ) :
    ∀ m ≤ M, 21 * sharpScale L K M m + 3 * (3 * L + 2) * 8 ^ (M - m) + 7 * L * 4 ^ (M - m) +
        21 * (5 * L + 2) * 2 ^ (M - m) =
      21 * m * K + 3 * (3 * L + 2) * 8 ^ M + 7 * L * 4 ^ M + 21 * (5 * L + 2) * 2 ^ M := by
  intro m
  induction m with
  | zero => intro _; simp [sharpScale]
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    set Z := 2 ^ (M - (m + 1)) with hZ
    have e2 : 2 ^ (M - m) = 2 * Z := by
      rw [hZ, show M - m = M - (m + 1) + 1 by omega, pow_succ]; ring
    have e4 : ∀ k, 4 ^ k = 2 ^ k * 2 ^ k := fun k => by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
    have e8 : ∀ k, 8 ^ k = 2 ^ k * 2 ^ k * 2 ^ k := fun k => by
      rw [show (8 : ℕ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
    rw [e8, e4, e2] at h
    rw [e8 (M - (m + 1)), e4 (M - (m + 1)), ← hZ]
    simp only [sharpScale, sharpWindow]
    rw [← hZ]
    nlinarith [h]

/-- CHT Theorem 1.6 with geometric windows and the sharper Lemma 5.8. Write
{lit}`Q = M * K + (3 * (3 * L + 2) * 8^M + 7 * L * 4^M + 21 * (5 * L + 2) * 2^M) / 21`. Suppose
{lit}`2^M * (2 * L + 1) + Q < N - N'`, the entries {lit}`e 0, …, e (N - 1)` are at most
{lit}`2^M`, no row holds {lit}`L` zeros in a row, and no block from column {lit}`N'` on, at depth
at most {lit}`Q` and of length at least {lit}`K`, is valued in {lit}`{0, d}` with
{lit}`2 ≤ d ≤ 2^M`. Then the bottom entry {lit}`val e (N - 1) 0` is 0 or 1.

The length needed is about {lit}`(3 * L + 2) / 7 * 8^M + M * K`, against
{lit}`(24 / 7) * L * 8^M + M * K` for {lit}`deterministic_criterion_geometric`. -/
theorem deterministic_criterion_sharp_geometric (e : ℕ → ℕ) (M L N N' K : ℕ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN' : N' < N)
    (hbig : 2 ^ M * (2 * L + 1) +
      (M * K + (3 * (3 * L + 2) * 8 ^ M + 7 * L * 4 ^ M + 21 * (5 * L + 2) * 2 ^ M) / 21) <
      N - N')
    (h_i : ∀ j < N, val e 0 j ≤ 2 ^ M)
    (h_ii : ∀ i j, j + i + L ≤ N → ∃ h < L, val e i (j + h) ≠ 0)
    (h_iii : ∀ d i j k, 2 ≤ d → d ≤ 2 ^ M →
      i ≤ M * K + (3 * (3 * L + 2) * 8 ^ M + 7 * L * 4 ^ M + 21 * (5 * L + 2) * 2 ^ M) / 21 →
      K ≤ k → N' ≤ j → j + i + k ≤ N →
      ∃ h < k, val e i (j + h) ≠ 0 ∧ val e i (j + h) ≠ d) :
    val e (N - 1) 0 ≤ 1 := by
  set C := 3 * (3 * L + 2) * 8 ^ M + 7 * L * 4 ^ M + 21 * (5 * L + 2) * 2 ^ M with hC
  set Q := M * K + C / 21 with hQ
  have hmono : ∀ a b, a ≤ b → sharpScale L K M a ≤ sharpScale L K M b := by
    intro a b hab
    induction b with
    | zero => rw [show a = 0 by omega]
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with h | h
      · rw [h]
      · have := ih (by omega); simp only [sharpScale]; omega
  have hlast : sharpScale L K M M ≤ Q := by
    have h := sharpScale_closed L K M M le_rfl
    rw [Nat.sub_self, pow_zero, pow_zero, pow_zero] at h
    rw [hQ, Nat.le_iff_lt_add_one]
    have : 21 * sharpScale L K M M + 21 * 1 ≤ 21 * (M * K) + C := by
      have : 21 * M * K = 21 * (M * K) := by ring
      omega
    have hdiv := Nat.div_add_mod C 21
    have hmod := Nat.mod_lt C (show 0 < 21 by norm_num)
    omega
  refine deterministic_criterion_sharp e M L N N' (sharpScale L K M)
    (fun m => sharpWindow L (2 ^ (M - m))) (fun _ => K) hM hL hN' (fun _ _ _ => le_rfl)
    (fun m hm hmM => ?_) (by omega) h_i h_ii
    (fun m d i j k hm hmM hd1 hd2 hi hk hj hjk => h_iii d i j k ?_ ?_ ?_ hk hj hjk)
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [show n + 1 - 1 = n by omega]
    simp only [sharpScale]; omega
  · have : 1 ≤ 2 ^ (M - m) := Nat.one_le_two_pow
    omega
  · exact le_trans hd2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h1 : sharpScale L K M (n + 1) = sharpScale L K M n + sharpWindow L (2 ^ (M - (n + 1))) +
        K + 2 * ((2 * L + 1) * 2 ^ (M - (n + 1))) := rfl
    have h2 := hmono (n + 1) M hmM
    rw [show n + 1 - 1 = n by omega] at hi
    omega

/-! ## The criterion in guido-91's form

guido-91's axiom (iii) ({lit}`SeqNoShallowTwoValuedBlock`) counts columns from 1, so a block
may not end on the last entry of its row; Arzeno's form also covers that position. Applying
{lit}`deterministic_criterion` to {lit}`R - 1` raises every length threshold by 2, so every block
Arzeno's form asks about contains a block that guido-91's form rules out. The price is a strict
inequality on {lit}`R 0`. -/

/-- CHT Theorem 1.6 with the three axioms in their sequence form
({lit}`SeqNoLargeInitialValues`, {lit}`SeqNoLongZeroBlock`, {lit}`SeqNoShallowTwoValuedBlock`,
from {lit}`GilbreathCHT`). -/
theorem deterministic_criterion_seq (b : ℕ → ℕ) (M L N N' : ℕ) (R : ℕ → ℕ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN' : N' < N)
    (hR0 : 6 * L * 8 ^ M < R 0)
    (hRstep : ∀ m, 1 ≤ m → m ≤ M → 4 * R (m - 1) ≤ R m)
    (hRM : 2 * R M < N - N')
    (h_i : GilbreathCHT.SeqNoLargeInitialValues b N M)
    (h_ii : GilbreathCHT.SeqNoLongZeroBlock b N L)
    (h_iii : GilbreathCHT.SeqNoShallowTwoValuedBlock b N N' M R) :
    val b (N - 1) 0 ≤ 1 := by
  have hpos : ∀ m ≤ M, 1 ≤ R m := fun m hm => by
    have := scale_ge_zero R M hRstep m hm; omega
  refine deterministic_criterion b M L N N' (fun m => R m - 1) hM hL hN' (by omega)
    (fun m hm hmM => by have := hRstep m hm hmM; omega)
    (by have := hpos M le_rfl; omega)
    (fun j hj => by simpa using h_i j hj)
    (fun i j hij => h_ii i j (by omega) hij)
    (fun m d i j k hm hmM hd1 hd2 hi hk hj hjk => ?_)
  have h1 := hpos (m - 1) (by omega)
  have h2 := hRstep m hm hmM
  obtain ⟨t, ht, hne⟩ := h_iii m d i (k - 1) j hm hmM hd1 hd2 (by omega) (by omega) (by omega)
    (by omega)
  exact ⟨t, by omega, hne⟩

/-- {lit}`deterministic_criterion_seq` with the sharper Lemma 5.8: the bound on {lit}`R 0`
is {lit}`sharpWindow L (2^(M-1))` in place of {lit}`6 * L * 8^M`, strict for the same reason
(the {lit}`R - 1` shift). Proved from {lit}`deterministic_criterion_sharp_scalefree` exactly as
{lit}`deterministic_criterion_seq` is proved from {lit}`deterministic_criterion`. -/
theorem deterministic_criterion_sharp_seq (b : ℕ → ℕ) (M L N N' : ℕ) (R : ℕ → ℕ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN' : N' < N)
    (hR0 : sharpWindow L (2 ^ (M - 1)) < R 0)
    (hRstep : ∀ m, 1 ≤ m → m ≤ M → 4 * R (m - 1) ≤ R m)
    (hRM : 2 * R M < N - N')
    (h_i : GilbreathCHT.SeqNoLargeInitialValues b N M)
    (h_ii : GilbreathCHT.SeqNoLongZeroBlock b N L)
    (h_iii : GilbreathCHT.SeqNoShallowTwoValuedBlock b N N' M R) :
    val b (N - 1) 0 ≤ 1 := by
  have hpos : ∀ m ≤ M, 1 ≤ R m := fun m hm => by
    have := scale_ge_zero R M hRstep m hm; omega
  refine deterministic_criterion_sharp_scalefree b M L N N' (fun m => R m - 1) hM hL hN'
    (by omega)
    (fun m hm hmM => by have := hRstep m hm hmM; omega)
    (by have := hpos M le_rfl; omega)
    (fun j hj => by simpa using h_i j hj)
    (fun i j hij => h_ii i j (by omega) hij)
    (fun m d i j k hm hmM hd1 hd2 hi hk hj hjk => ?_)
  have h1 := hpos (m - 1) (by omega)
  have h2 := hRstep m hm hmM
  obtain ⟨t, ht, hne⟩ := h_iii m d i (k - 1) j hm hmM hd1 hd2 (by omega) (by omega) (by omega)
    (by omega)
  exact ⟨t, by omega, hne⟩

/-- A list is the prefix of the sequence it defines. -/
theorem prefixList_getD (a : List ℕ) : GilbreathCHT.prefixList (fun n => a.getD n 0) a.length = a := by
  apply List.ext_getElem
  · simp [GilbreathCHT.prefixList]
  · intro n h1 h2
    simp [GilbreathCHT.prefixList, List.getD_eq_getElem?_getD, h2]

/-- CHT Theorem 1.6 in guido-91's list form ({lit}`arr`, columns from 1), with
{lit}`R 0 > 6 * L * 8^M` in place of guido-91's {lit}`17`. -/
theorem deterministic_criterion_list (a : List ℕ) (M L N' : ℕ) (R : ℕ → ℕ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN'1 : 1 ≤ N') (hN' : N' < a.length)
    (hR0 : 6 * L * 8 ^ M < R 0)
    (hRstep : ∀ m, 1 ≤ m → m ≤ M → 4 * R (m - 1) ≤ R m)
    (hRM : 2 * R M < a.length - N')
    (h_i : GilbreathCHT.NoLargeInitialValues a M)
    (h_ii : GilbreathCHT.NoLongZeroBlock a a.length L)
    (h_iii : GilbreathCHT.NoShallowTwoValuedBlock a a.length N' M R) :
    GilbreathCHT.arr a (a.length - 1) 1 ≤ 1 := by
  set b : ℕ → ℕ := fun n => a.getD n 0
  have ha : GilbreathCHT.prefixList b a.length = a := prefixList_getD a
  have hLN : L ≤ a.length := by
    have h8 : 1 ≤ 8 ^ M := Nat.one_le_pow _ _ (by norm_num)
    have : L ≤ 6 * L * 8 ^ M := by
      calc L = L * 1 * 1 := by ring
        _ ≤ L * 6 * 8 ^ M := by gcongr; omega
        _ = 6 * L * 8 ^ M := by ring
    have := scale_ge_zero R M hRstep M le_rfl
    omega
  obtain ⟨N, hN⟩ : ∃ N, a.length = N := ⟨_, rfl⟩
  rw [hN] at ha hLN hN' hRM h_ii h_iii ⊢
  rw [← ha] at h_i h_ii h_iii ⊢
  rw [GilbreathCHT.arr_bottom b _ (by omega)]
  exact deterministic_criterion_seq b M L N N' R hM hL hN' hR0 hRstep hRM
    ((GilbreathCHT.noLargeInitialValues_iff b _ M).1 h_i)
    ((GilbreathCHT.noLongZeroBlock_iff b _ L hLN).1 h_ii)
    ((GilbreathCHT.noShallowTwoValuedBlock_iff b _ N' M R hN'1).1 h_iii)

/-- {lit}`deterministic_criterion_list` with the sharper Lemma 5.8: the bound on {lit}`R 0` is
{lit}`sharpWindow L (2^(M-1))` in place of {lit}`6 * L * 8^M`. -/
theorem deterministic_criterion_sharp_list (a : List ℕ) (M L N' : ℕ) (R : ℕ → ℕ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN'1 : 1 ≤ N') (hN' : N' < a.length)
    (hR0 : sharpWindow L (2 ^ (M - 1)) < R 0)
    (hRstep : ∀ m, 1 ≤ m → m ≤ M → 4 * R (m - 1) ≤ R m)
    (hRM : 2 * R M < a.length - N')
    (h_i : GilbreathCHT.NoLargeInitialValues a M)
    (h_ii : GilbreathCHT.NoLongZeroBlock a a.length L)
    (h_iii : GilbreathCHT.NoShallowTwoValuedBlock a a.length N' M R) :
    GilbreathCHT.arr a (a.length - 1) 1 ≤ 1 := by
  set b : ℕ → ℕ := fun n => a.getD n 0
  have ha : GilbreathCHT.prefixList b a.length = a := prefixList_getD a
  have hLN : L ≤ a.length := by
    have hY : (1 : ℕ) ≤ 2 ^ (M - 1) := Nat.one_le_two_pow
    have hmar := margin_le_sharpWindow L hY
    have : L ≤ (4 * L + 2) * 2 ^ (M - 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := scale_ge_zero R M hRstep M le_rfl
    omega
  obtain ⟨N, hN⟩ : ∃ N, a.length = N := ⟨_, rfl⟩
  rw [hN] at ha hLN hN' hRM h_ii h_iii ⊢
  rw [← ha] at h_i h_ii h_iii ⊢
  rw [GilbreathCHT.arr_bottom b _ (by omega)]
  exact deterministic_criterion_sharp_seq b M L N N' R hM hL hN' hR0 hRstep hRM
    ((GilbreathCHT.noLargeInitialValues_iff b _ M).1 h_i)
    ((GilbreathCHT.noLongZeroBlock_iff b _ L hLN).1 h_ii)
    ((GilbreathCHT.noShallowTwoValuedBlock_iff b _ N' M R hN'1).1 h_iii)

/-! ## The reduction to the halved gaps

Row 1 of the prime triangle is {lit}`1, 2 g 0, 2 g 1, …` with {lit}`g` the halved gaps
between consecutive odd primes. The head of each later row is the absolute difference between the
previous head and twice the head of the same row over {lit}`g`. So the prime heads stay 1 exactly
when every head over {lit}`g` is 0 or 1. This is guido-91's {lit}`gilbreath_of_halfGaps`
({lit}`CHT/Enunciado.lean`, commit {lit}`d15a02f9838327039476372569e95932d7c6e5a7`), restated on
{lit}`val` and sharpened to an equivalence, row by row. -/

/-- Shifting the sequence shifts the triangle. -/
theorem val_shift (a : ℕ → ℕ) (i j : ℕ) : val (fun n => a (n + 1)) i j = val a i (j + 1) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih => simp only [val_succ, ih]

/-- Doubling the sequence doubles the triangle. -/
theorem val_double (a : ℕ → ℕ) (i j : ℕ) : val (fun n => 2 * a n) i j = 2 * val a i j := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih => simp only [val_succ, ih, absDiff_eq]; omega

/-- The head recursion: if {lit}`q (j + 1) = 2 * g j`, the head of row {lit}`t + 1` over
{lit}`q` is the absolute difference between the head of row {lit}`t` and twice the head of row
{lit}`t` over {lit}`g`. -/
theorem head_step (q g : ℕ → ℕ) (hq : ∀ j, q (j + 1) = 2 * g j) (t : ℕ) :
    val q (t + 1) 0 = absDiff (val q t 0) (2 * val g t 0) := by
  rw [val_succ, ← val_shift, ← val_double]
  congr 2
  funext n
  exact hq n

/-- If {lit}`q 0 = 1` and {lit}`q (j + 1) = 2 * g j`, the heads of rows {lit}`0, …, K` over
{lit}`q` are all 1 exactly when the heads of rows {lit}`0, …, K - 1` over {lit}`g` are at
most 1. -/
theorem heads_one_iff (q g : ℕ → ℕ) (hq0 : q 0 = 1) (hq : ∀ j, q (j + 1) = 2 * g j) (K : ℕ) :
    (∀ t ≤ K, val q t 0 = 1) ↔ ∀ t < K, val g t 0 ≤ 1 := by
  constructor
  · intro h t ht
    have h1 := h (t + 1) ht
    rw [head_step q g hq, h t (by omega), absDiff_eq] at h1
    omega
  · intro h t
    induction t with
    | zero => intro _; exact hq0
    | succ t ih =>
      intro ht
      rw [head_step q g hq, ih (by omega), absDiff_eq]
      have := h t (by omega)
      omega

/-- The halved gap {lit}`(p (n + 2) - p (n + 1)) / 2` between consecutive odd primes, with
{lit}`p = Nat.nth Nat.Prime` counted from 0 (so {lit}`p 0 = 2`). -/
noncomputable def halfGap (n : ℕ) : ℕ := (Nat.nth Nat.Prime (n + 2) - Nat.nth Nat.Prime (n + 1)) / 2

/-- Row 1 of the prime triangle is {lit}`1` followed by twice the halved gaps. -/
theorem primes_row_one :
    val (Nat.nth Nat.Prime) 1 0 = 1 ∧ ∀ j, val (Nat.nth Nat.Prime) 1 (j + 1) = 2 * halfGap j := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨?_, fun j => ?_⟩
  · simp [absDiff_eq, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  · have hev := ((primes_val_parity 1 le_rfl).2 (j + 1) (by omega))
    have hlt : Nat.nth Nat.Prime (j + 1) < Nat.nth Nat.Prime (j + 2) := hmono (by omega)
    have hrow : val (Nat.nth Nat.Prime) 1 (j + 1) =
        Nat.nth Nat.Prime (j + 2) - Nat.nth Nat.Prime (j + 1) := by
      simp only [val_succ, val_zero, absDiff_eq, Nat.add_assoc, Nat.reduceAdd]
      omega
    rw [hrow] at hev ⊢
    obtain ⟨r, hr⟩ := hev
    unfold halfGap
    omega

/-- The reduction, row by row: rows {lit}`1, …, K + 1` of the prime triangle start with 1
exactly when rows {lit}`0, …, K - 1` of the triangle over the halved gaps start with 0 or 1. -/
theorem primes_heads_iff_halfGap (K : ℕ) :
    (∀ i, 1 ≤ i → i ≤ K + 1 → val (Nat.nth Nat.Prime) i 0 = 1) ↔
      ∀ t < K, val halfGap t 0 ≤ 1 := by
  obtain ⟨h0, h1⟩ := primes_row_one
  rw [← heads_one_iff (val (Nat.nth Nat.Prime) 1) halfGap h0 h1 K]
  constructor
  · intro h t ht
    have := h (1 + t) (by omega) (by omega)
    rwa [val_add] at this
  · intro h i hi hiK
    obtain ⟨t, rfl⟩ : ∃ t, i = 1 + t := ⟨i - 1, by omega⟩
    rw [val_add]
    exact h t (by omega)

/-- Gilbreath's conjecture holds exactly when every row of the triangle over the halved gaps
starts with 0 or 1. -/
theorem gilbreath_iff_halfGap_heads :
    (∀ i, 1 ≤ i → val (Nat.nth Nat.Prime) i 0 = 1) ↔ ∀ t, val halfGap t 0 ≤ 1 := by
  constructor
  · intro h t
    exact (primes_heads_iff_halfGap (t + 1)).1 (fun i hi _ => h i hi) t (by omega)
  · intro h i hi
    exact (primes_heads_iff_halfGap i).2 (fun t _ => h t) i hi (by omega)

/-! ## Windows: the hypotheses only in a band of rows

The entry in row {lit}`W - 1`, column {lit}`s` depends only on the {lit}`W` entries
{lit}`e s, …, e (s + W - 1)`, so the sharp criterion applied to that window bounds it. If every
window of length {lit}`W` inside the first {lit}`S` entries meets the hypotheses, row
{lit}`W - 1` is {lit}`0`/{lit}`1`-valued over those columns, and so is every later row of the
triangle on the first {lit}`S` entries. The hypotheses then concern only rows below {lit}`W`,
and only blocks at depth at most {lit}`sharpDepth L K M`. -/

/-- The depth bound {lit}`Q` of {lit}`deterministic_criterion_sharp_geometric`. -/
def sharpDepth (L K M : ℕ) : ℕ :=
  M * K + (3 * (3 * L + 2) * 8 ^ M + 7 * L * 4 ^ M + 21 * (5 * L + 2) * 2 ^ M) / 21

/-- Shifting the first row by {lit}`s` shifts every row by {lit}`s`. -/
theorem val_shift_by (a : ℕ → ℕ) (s i j : ℕ) :
    val (fun n => a (n + s)) i j = val a i (j + s) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih => simp only [val_succ, ih, Nat.add_right_comm j 1 s]

/-- The hypotheses of the sharp criterion on every window of length {lit}`W` inside the first
{lit}`S` entries, stated on the band of rows below {lit}`W`: entries at most {lit}`2 ^ M`, no
{lit}`L` zeros in a row, and no {lit}`{0, d}` block of length at least {lit}`K` at depth at most
{lit}`sharpDepth L K M`. -/
def BandHyp (e : ℕ → ℕ) (S M L K W : ℕ) : Prop :=
  1 ≤ M ∧ 1 ≤ L ∧ 2 ^ M * (2 * L + 1) + sharpDepth L K M < W ∧
  (∀ j < S, e j ≤ 2 ^ M) ∧
  (∀ i j, i < W → j + i + L ≤ S → ∃ h < L, val e i (j + h) ≠ 0) ∧
  (∀ d i j k, 2 ≤ d → d ≤ 2 ^ M → i ≤ sharpDepth L K M → K ≤ k → j + i + k ≤ S →
    ∃ h < k, val e i (j + h) ≠ 0 ∧ val e i (j + h) ≠ d)

/-- **Window form of the sharp criterion.** Under {lit}`BandHyp`, every entry of row {lit}`W - 1`
whose window fits in the first {lit}`S` entries is {lit}`0` or {lit}`1`. -/
theorem window_entry_le_one (e : ℕ → ℕ) (S M L K W : ℕ) (h : BandHyp e S M L K W)
    (s : ℕ) (hs : s + W ≤ S) : val e (W - 1) s ≤ 1 := by
  obtain ⟨hM, hL, hbig, h_i, h_ii, h_iii⟩ := h
  have key := deterministic_criterion_sharp_geometric (fun n => e (n + s)) M L W 0 K hM hL
    (by omega) (by unfold sharpDepth at hbig; omega)
    (fun j hj => by simp only [val_zero]; exact h_i (j + s) (by omega))
    (fun i j hij => by
      obtain ⟨t, ht, hne⟩ := h_ii i (j + s) (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [val_shift_by, show j + t + s = j + s + t by omega]
      exact hne)
    (fun d i j k hd1 hd2 hi hk _ hjk => by
      obtain ⟨t, ht, hne⟩ := h_iii d i (j + s) k hd1 hd2 hi hk (by omega)
      refine ⟨t, ht, ?_⟩
      rw [val_shift_by, show j + t + s = j + s + t by omega]
      exact hne)
  rwa [val_shift_by, Nat.zero_add] at key

/-- Under {lit}`BandHyp`, every entry of the triangle on the first {lit}`S` entries at depth at
least {lit}`W - 1` is {lit}`0` or {lit}`1`. -/
theorem band_rows_le_one (e : ℕ → ℕ) (S M L K W : ℕ) (h : BandHyp e S M L K W)
    (i j : ℕ) (hi : W - 1 ≤ i) (hij : i + j < S) : val e i j ≤ 1 := by
  have hW : 1 ≤ W := by have := h.2.2.1; omega
  let b : ℕ → ℕ := fun c => if c + W ≤ S then val e (W - 1) c else 0
  have hb : ∀ c, b c ≤ 1 := fun c => by
    simp only [b]; split_ifs with hc
    · exact window_entry_le_one e S M L K W h c hc
    · omega
  obtain ⟨k, rfl⟩ : ∃ k, i = (W - 1) + k := ⟨i - (W - 1), by omega⟩
  rw [val_add, val_congr (b := b) (fun c hc1 hc2 => by
    simp only [b]; rw [ite_eq_left_iff.2 fun h => absurd (by omega) h])]
  exact val_le hb k j

/-- **Gilbreath from bands.** Suppose rows {lit}`0, …, T₀ - 1` of the triangle over the halved
gaps start with 0 or 1, and for every {lit}`S > T₀` some {lit}`M, L, K` and {lit}`W ≤ S` meet
{lit}`BandHyp` on the first {lit}`S` halved gaps. Then every row of the prime triangle after
the first starts with 1. -/
theorem gilbreath_of_bands (T₀ : ℕ) (hlow : ∀ t < T₀, val halfGap t 0 ≤ 1)
    (hband : ∀ S, T₀ < S → ∃ M L K W, W ≤ S ∧ BandHyp halfGap S M L K W) :
    ∀ i, 1 ≤ i → val (Nat.nth Nat.Prime) i 0 = 1 := by
  refine gilbreath_iff_halfGap_heads.2 fun t => ?_
  by_cases ht : t < T₀
  · exact hlow t ht
  · obtain ⟨M, L, K, W, hWS, hB⟩ := hband (t + 1) (by omega)
    exact band_rows_le_one halfGap (t + 1) M L K W hB t 0 (by omega) (by omega)

/-! ## The hypotheses can be met

A check that {lit}`deterministic_criterion_uniform` is not vacuous: an explicit 0/1 sequence of
length 880 meets every hypothesis with {lit}`M = 1`, {lit}`L = K = 12` and {lit}`N' = 0`. On
0/1 rows the map is exclusive or, so a row of {lit}`n` entries is stored as the bits of a
number and the next row is {lit}`(r ^^^ (r >>> 1)) % 2^(n - 1)`. A row has no {lit}`L` zeros in
a row exactly when the bits of {lit}`r ||| (r >>> 1) ||| … ||| (r >>> (L - 1))` below
{lit}`n + 1 - L` are all set. The kernel evaluates the check by {lit}`decide +kernel`. -/

/-- {lit}`r ||| (r >>> 1) ||| … ||| (r >>> (k - 1))`. -/
def orShifts (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (r >>> k) ||| orShifts r k

theorem testBit_orShifts (r k j : ℕ) :
    (orShifts r k).testBit j = true ↔ ∃ h < k, r.testBit (j + h) = true := by
  induction k with
  | zero => simp [orShifts]
  | succ k ih =>
    simp only [orShifts, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨h, hh, hb⟩)
      · exact ⟨k, by omega, by rwa [Nat.add_comm]⟩
      · exact ⟨h, by omega, hb⟩
    · rintro ⟨h, hh, hb⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hlt | rfl
      · exact Or.inr ⟨h, hlt, hb⟩
      · exact Or.inl (by rwa [Nat.add_comm])

/-- The bit check, row by row: {lit}`t` rows starting from a row of {lit}`n` bits {lit}`r`. -/
def bitsOk (L : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | r, n, t + 1 =>
    (n < L || (orShifts r L) % 2 ^ (n + 1 - L) == 2 ^ (n + 1 - L) - 1) &&
      bitsOk L ((r ^^^ (r >>> 1)) % 2 ^ (n - 1)) (n - 1) t

/-- On a 0/1 sequence, a passing bit check rules out {lit}`L` zeros in a row in the rows it
covers. -/
theorem bitsOk_sound (e : ℕ → ℕ) (he : ∀ j, e j ≤ 1) (L : ℕ) (hL : 1 ≤ L) :
    ∀ T t r n, bitsOk L r n T = true →
      (∀ j < n, r.testBit j = decide (val e t j = 1)) →
      ∀ s < T, ∀ j, j + s + L ≤ n → ∃ h < L, val e (t + s) (j + h) ≠ 0 := by
  have h01 : ∀ i j, val e i j ≤ 1 := val_le he
  intro T
  induction T with
  | zero => intro _ _ _ _ _ s hs; omega
  | succ T ih =>
    intro t r n hok hr s hs j hj
    simp only [bitsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨hrow, hrest⟩ := hok
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · -- the current row
      rcases hrow with hlt | hmod
      · omega
      have hbit : (orShifts r L).testBit j = true := by
        have h1 : (orShifts r L % 2 ^ (n + 1 - L)).testBit j = true := by
          rw [hmod, Nat.testBit_two_pow_sub_one]; simp; omega
        rw [Nat.testBit_mod_two_pow] at h1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact h1.2
      obtain ⟨h, hh, hb⟩ := (testBit_orShifts r L j).1 hbit
      refine ⟨h, hh, ?_⟩
      rw [hr (j + h) (by omega)] at hb
      simp only [decide_eq_true_eq] at hb
      simp [hb]
    · -- later rows: the next row is the exclusive or of neighbours
      have hr' : ∀ j < n - 1, ((r ^^^ (r >>> 1)) % 2 ^ (n - 1)).testBit j =
          decide (val e (t + 1) j = 1) := by
        intro j hj
        rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftRight,
          hr j (by omega), Nat.add_comm 1 j, hr (j + 1) (by omega), val_succ]
        rcases (show val e t j = 0 ∨ val e t j = 1 by have := h01 t j; omega) with ha | ha <;>
          rcases (show val e t (j + 1) = 0 ∨ val e t (j + 1) = 1 by
            have := h01 t (j + 1); omega) with hb | hb <;>
          simp [ha, hb, hj, absDiff]
      have := ih (t + 1) _ (n - 1) hrest hr' (s - 1) (by omega) j (by omega)
      rwa [show t + 1 + (s - 1) = t + s by omega] at this

/-- The witness: bit {lit}`j` is entry {lit}`j`. -/
def witnessBits : ℕ := 0x877ba93ebfc3a416c4f85908953923126d746fc34dfa299a51576e1de38a31876f873e712d7ddf206da23d480121ef97167df6d76fc188d27dc91d02209bd072708b02896df78c52009de5e708209d0c9c5caa711cb3eb67d051eaa3a6b7feb91790c2c14abab8956e5d7cc26e3d

/-- The witness as a 0/1 sequence. -/
def witness (j : ℕ) : ℕ := if witnessBits.testBit j then 1 else 0

theorem witness_bitsOk : bitsOk 12 witnessBits 880 880 = true := by decide +kernel

/-- The hypotheses of {lit}`deterministic_criterion_uniform` are consistent: the 0/1 sequence
{lit}`witness` meets all of them with {lit}`M = 1`, {lit}`L = K = 12`, {lit}`N = 880` and
{lit}`N' = 0`. Its entries are 0 and 1, so the conclusion holds for it trivially; the point is
that hypothesis (ii) can hold on every row of a triangle that long. -/
theorem uniform_hypotheses_satisfiable :
    let M := 1; let L := 12; let N := 880; let N' := 0; let K := 12
    2 ^ M * (2 * L + 1) + M * (6 * L * 8 ^ M + K + 10 * L * 2 ^ M) < N - N' ∧
    (∀ j < N, val witness 0 j ≤ 2 ^ M) ∧
    (∀ i j, j + i + L ≤ N → ∃ h < L, val witness i (j + h) ≠ 0) ∧
    (∀ d i j k, 2 ≤ d → d ≤ 2 ^ M →
      i ≤ M * (6 * L * 8 ^ M + K + 10 * L * 2 ^ M) → K ≤ k →
      N' ≤ j → j + i + k ≤ N →
      ∃ h < k, val witness i (j + h) ≠ 0 ∧ val witness i (j + h) ≠ d) := by
  intro M L N N' K
  have hw : ∀ j, witness j ≤ 1 := fun j => by unfold witness; split <;> omega
  have hii : ∀ i j, j + i + 12 ≤ 880 → ∃ h < 12, val witness i (j + h) ≠ 0 := by
    intro i j hij
    have := bitsOk_sound witness hw 12 (by norm_num) 880 0 witnessBits 880 witness_bitsOk
      (fun j _ => by unfold witness; by_cases h : witnessBits.testBit j <;> simp [h]) i
      (by omega) j
      (by omega)
    simpa using this
  refine ⟨by norm_num, fun j _ => le_trans (hw j) (by norm_num), hii, ?_⟩
  intro d i j k hd _ _ hk _ hjk
  obtain ⟨h, hh, hne⟩ := hii i j (by omega)
  exact ⟨h, by omega, hne, by have := val_le hw i (j + h); omega⟩

/-! ### A witness with entries 2

The 0/1 witness makes the conclusion automatic. The second witness has entries in
{lit}`{0, 1, 2}`, 288 of them equal to 2, and a 2 survives to row 10. Its bottom entry is even, so parity alone
allows 0 or 2 there and only the theorem rules out 2. Its rows' parities are the
0/1 array of its parity sequence, which passes the same bit check, so every window of 12 in every
row holds an odd entry. That gives (ii), and (iii) too: a block valued in {lit}`{0, 2}` has no
odd entry. -/

/-- The array mod 2 is the array of the entries mod 2. -/
theorem val_mod_two (e : ℕ → ℕ) (i j : ℕ) : val e i j % 2 = val (fun n => e n % 2) i j := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [val_succ, val_succ, ← ih j, ← ih (j + 1), absDiff_eq, absDiff_eq]
    omega

/-- Bit {lit}`j` set: entry {lit}`j` is 1. -/
def witness2Odd : ℕ := 0xb09b5564fc4cbc90120821668a3540d20101c7c2400b282a98463a15e00420178e851e31248d0b246e0e2d480126e807100e157229120813115798a2180094b64a0b20c62c81c4620e2d7526a0a4b5088ccb0cf0c430a34d8a006b742003cf14634206d20a3a88a40273004600ea

/-- Bit {lit}`j` set: entry {lit}`j` is 2. -/
def witness2Two : ℕ := 0x60aa8b0282422889479e9970c29f098eae1029081450c125890480121a00e0617061c8d26204430170d012e841011005d1080c904de0286aa8451d054f23009060c93881763985b1c280880d4048a1733010063a8248200412140904e82043088d9801e5857342d00c24a90f11

/-- The second witness, with entries in {lit}`{0, 1, 2}`. -/
def witness2 (j : ℕ) : ℕ := if witness2Odd.testBit j then 1 else if witness2Two.testBit j then 2 else 0

theorem witness2_bitsOk : bitsOk 12 witness2Odd 880 880 = true := by decide +kernel

/-- A 2 survives to row 10 of the second witness's triangle. -/
theorem witness2_two_at_row_ten : val witness2 10 130 = 2 := by decide +kernel

/-- The hypotheses of {lit}`deterministic_criterion_uniform` also hold for {lit}`witness2`, whose
entries reach 2 (so the conclusion is not automatic), with the same parameters as
{lit}`uniform_hypotheses_satisfiable`. -/
theorem uniform_hypotheses_satisfiable_two :
    let M := 1; let L := 12; let N := 880; let N' := 0; let K := 12
    2 ^ M * (2 * L + 1) + M * (6 * L * 8 ^ M + K + 10 * L * 2 ^ M) < N - N' ∧
    (∀ j < N, val witness2 0 j ≤ 2 ^ M) ∧
    (∀ i j, j + i + L ≤ N → ∃ h < L, val witness2 i (j + h) ≠ 0) ∧
    (∀ d i j k, 2 ≤ d → d ≤ 2 ^ M →
      i ≤ M * (6 * L * 8 ^ M + K + 10 * L * 2 ^ M) → K ≤ k →
      N' ≤ j → j + i + k ≤ N →
      ∃ h < k, val witness2 i (j + h) ≠ 0 ∧ val witness2 i (j + h) ≠ d) := by
  intro M L N N' K
  set p : ℕ → ℕ := fun n => witness2 n % 2
  have hp : ∀ j, p j ≤ 1 := fun j => by simp only [p]; omega
  have hodd : ∀ i j, j + i + 12 ≤ 880 → ∃ h < 12, val witness2 i (j + h) % 2 = 1 := by
    intro i j hij
    obtain ⟨h, hh, hne⟩ := bitsOk_sound p hp 12 (by norm_num) 880 0 witness2Odd 880
      witness2_bitsOk (fun j _ => by
        simp only [p, witness2]
        by_cases h1 : witness2Odd.testBit j <;> by_cases h2 : witness2Two.testBit j <;>
          simp [h1, h2]) i (by omega) j (by omega)
    refine ⟨h, hh, ?_⟩
    rw [val_mod_two]
    change val p i (j + h) = 1
    have := val_le hp i (j + h)
    rw [Nat.zero_add] at hne
    omega
  refine ⟨by norm_num, fun j _ => ?_, fun i j hij => ?_, ?_⟩
  · show witness2 j ≤ 2 ^ 1
    unfold witness2; split_ifs <;> norm_num
  · obtain ⟨h, hh, hodd'⟩ := hodd i j hij
    exact ⟨h, hh, by omega⟩
  · intro d i j k hd hd2 _ hk _ hjk
    have h2 : 2 ^ M = 2 := rfl
    obtain ⟨h, hh, hodd'⟩ := hodd i j (by omega)
    exact ⟨h, by omega, by omega, by omega⟩

/-- {lit}`deterministic_criterion_sharp_uniform` is not vacuous either: {lit}`witness2` meets its
hypotheses with the same parameters, and with far more room. The length condition needs 174 of
the 880 entries available where the unsharp form needs 878. Hypotheses (i) and (ii) are
untouched, and (iii) only weakens: the sharper step bounds its depth by 124 rather than 828. -/
theorem sharp_uniform_hypotheses_satisfiable_two :
    let M := 1; let L := 12; let N := 880; let N' := 0; let K := 12
    2 ^ M * (2 * L + 1) + M * sharpDelta L K M < N - N' ∧
    (∀ j < N, val witness2 0 j ≤ 2 ^ M) ∧
    (∀ i j, j + i + L ≤ N → ∃ h < L, val witness2 i (j + h) ≠ 0) ∧
    (∀ d i j k, 2 ≤ d → d ≤ 2 ^ M →
      i ≤ M * sharpDelta L K M → K ≤ k →
      N' ≤ j → j + i + k ≤ N →
      ∃ h < k, val witness2 i (j + h) ≠ 0 ∧ val witness2 i (j + h) ≠ d) := by
  obtain ⟨-, h_i, h_ii, h_iii⟩ := uniform_hypotheses_satisfiable_two
  have hΔ : sharpDelta 12 12 1 = 124 := by norm_num [sharpDelta, sharpWindow]
  refine ⟨by rw [hΔ]; norm_num, h_i, h_ii, fun d i j k hd hd2 hi hk hj hjk => ?_⟩
  rw [hΔ] at hi
  exact h_iii d i j k hd hd2 (by norm_num at hi ⊢; omega) hk hj hjk

/-- {lit}`t` rows of the 0/1 array, stored as bits, starting from a row of {lit}`n` bits. -/
def xorRows : ℕ → ℕ → ℕ → ℕ
  | r, _, 0 => r
  | r, n, t + 1 => xorRows ((r ^^^ (r >>> 1)) % 2 ^ (n - 1)) (n - 1) t

/-- On a 0/1 sequence, {lit}`xorRows` computes the rows of the array. -/
theorem xorRows_testBit (e : ℕ → ℕ) (he : ∀ j, e j ≤ 1) :
    ∀ t t₀ r n, (∀ j < n, r.testBit j = decide (val e t₀ j = 1)) →
      ∀ j < n - t, (xorRows r n t).testBit j = decide (val e (t₀ + t) j = 1) := by
  have h01 : ∀ i j, val e i j ≤ 1 := val_le he
  intro t
  induction t with
  | zero => intro t₀ r n hr j hj; exact hr j (by omega)
  | succ t ih =>
    intro t₀ r n hr j hj
    have hr' : ∀ j < n - 1, ((r ^^^ (r >>> 1)) % 2 ^ (n - 1)).testBit j =
        decide (val e (t₀ + 1) j = 1) := by
      intro j hj
      rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftRight,
        hr j (by omega), Nat.add_comm 1 j, hr (j + 1) (by omega), val_succ]
      rcases (show val e t₀ j = 0 ∨ val e t₀ j = 1 by have := h01 t₀ j; omega) with ha | ha <;>
        rcases (show val e t₀ (j + 1) = 0 ∨ val e t₀ (j + 1) = 1 by
          have := h01 t₀ (j + 1); omega) with hb | hb <;>
        simp [ha, hb, hj, absDiff]
    have := ih (t₀ + 1) _ (n - 1) hr' j (by omega)
    rw [xorRows]
    rwa [show t₀ + 1 + t = t₀ + (t + 1) by omega] at this

/-- The bottom entry of {lit}`witness2`'s triangle is even, so it is 0 or 2; parity does not
decide between them, and {lit}`deterministic_criterion_uniform` rules out 2. -/
theorem witness2_bottom_even : val witness2 879 0 % 2 = 0 := by
  set p : ℕ → ℕ := fun n => witness2 n % 2
  have hp : ∀ j, p j ≤ 1 := fun j => by simp only [p]; omega
  have h := xorRows_testBit p hp 879 0 witness2Odd 880 (fun j _ => by
      simp only [p, witness2]
      by_cases h1 : witness2Odd.testBit j <;> by_cases h2 : witness2Two.testBit j <;>
        simp [h1, h2]) 0 (by norm_num)
  have hb : (xorRows witness2Odd 880 879).testBit 0 = false := by decide +kernel
  rw [hb, Nat.zero_add] at h
  rw [val_mod_two]
  change val p 879 0 = 0
  have := val_le hp 879 0
  have hne : val p 879 0 ≠ 1 := decide_eq_false_iff_not.mp h.symm
  omega

/-- The criterion applied, end to end. {lit}`witness2` meets the hypotheses of
{lit}`deterministic_criterion_uniform` ({lit}`uniform_hypotheses_satisfiable_two`), so its bottom
entry is at most 1; it is even ({lit}`witness2_bottom_even`), so it is 0. Parity alone leaves 0
and 2, and the triangle is 880 rows deep over entries reaching 2, so no kernel evaluation
settles it here: the criterion does. -/
theorem witness2_bottom_zero : val witness2 879 0 = 0 := by
  obtain ⟨hbig, h_i, h_ii, h_iii⟩ := uniform_hypotheses_satisfiable_two
  have hle : val witness2 879 0 ≤ 1 :=
    deterministic_criterion_uniform witness2 1 12 880 0 12 le_rfl (by norm_num) (by norm_num)
      hbig h_i h_ii h_iii
  have heven := witness2_bottom_even
  omega

/-- What the sharper step buys at the witness parameters ({lit}`M = 1`, {lit}`L = K = 12`):
the length the criterion needs falls from 878 to 174, against the witness's
{lit}`N - N' = 880`. The original fits with 2 to spare, the sharper one with 706. -/
example : 2 ^ 1 * (2 * 12 + 1) + 1 * sharpDelta 12 12 1 = 174 ∧
    2 ^ 1 * (2 * 12 + 1) + 1 * (6 * 12 * 8 ^ 1 + 12 + 10 * 12 * 2 ^ 1) = 878 :=
  ⟨by norm_num [sharpDelta, sharpWindow], by norm_num⟩

/-! ## Only parity commutes with the step

A bridge from the triangle to Fourier or multiplicative machinery needs a cellwise avatar
{lit}`f` turning one difference step into one multiplication, that is
{lit}`f (absDiff x y) = f x / f y`. There is exactly one, the parity character: symmetry of
{lit}`absDiff` forces every value into the 2-torsion, and the relation at {lit}`y = 1` then fixes
{lit}`f n = f 1 ^ n`. So no character of order above 2 follows the map, and the residues mod 4 of
the primes are what the deep rows record (note 15).

This covers cellwise avatars only. A functional of a whole row, linear or not, is not of this
shape and is not excluded here; {lit}`Tessella.Proofs.GilbreathLinearAvatar` settles the linear
case separately and says what stays open. -/

/-- The only cellwise character avatar of the absolute-difference step is the parity character:
if {lit}`f (absDiff x y) = f x / f y` for all {lit}`x` and {lit}`y`, then {lit}`f 1` is
2-torsion and {lit}`f n = f 1 ^ n`. -/
theorem cellwise_avatar_eq_parity {A : Type*} [CommGroup A] (f : ℕ → A)
    (hf : ∀ x y, f (absDiff x y) = f x / f y) :
    f 1 ^ 2 = 1 ∧ ∀ n, f n = f 1 ^ n := by
  have h0 : f 0 = 1 := by
    have := hf 0 0
    simpa [absDiff] using this
  have hsq : ∀ x, f x * f x = 1 := by
    intro x
    have h := hf x 0
    have h' := hf 0 x
    rw [Tessella.Proofs.GilbreathFolds.absDiff_comm] at h'
    rw [h'] at h
    have := div_eq_div_iff_mul_eq_mul.mp h.symm
    simpa [h0] using this
  have hstep : ∀ x, f (x + 1) = f x * f 1 := by
    intro x
    have h := hf (x + 1) 1
    rw [show absDiff (x + 1) 1 = x by unfold absDiff; split <;> omega] at h
    exact div_eq_iff_eq_mul.mp h.symm
  refine ⟨by rw [pow_two]; exact hsq 1, fun n => ?_⟩
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [hstep, ih, pow_succ]

end Tessella.Proofs.GilbreathTowers
