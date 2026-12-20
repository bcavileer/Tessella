module

public import Tessella.Proofs.Core.GilbreathFolds

/-!
# Triangles, parentage and towers

The deterministic part of Chase, Hunter and Tao's argument (arXiv 2607.08712, §3): a
large entry at the bottom of a triangle with small entries forces a tower of triangles
above it, each valued in {lit}`{0, d}` for increasing {lit}`d ≥ 2`, reaching the top block.
Every top entry shares a left or a right position with some triangle of the tower, and by
separation the values of that top entry which keep the tower attained contain no two
consecutive integers. This is the statement Perez Ibarra and Flores Rodriguez use
(arXiv 2612.17568, Proposition 2.6) without the count of towers.

The proofs follow Leonardo Arzeno's {lit}`gilbreath-lean4` (Apache-2.0, commit
{lit}`ea8d7fc686fe9b05ca010d889e6d2b2839fe427a`, file {lit}`Gilbreath/BaseCombinatoria.lean`),
restated on {lit}`val a i j`. Locations are {lit}`(i, j)` with depth {lit}`i`; the triangle
with top block {lit}`(i₀, j₀) + [L]` is {lit}`InTriangle i₀ j₀ L`.
-/

@[expose] public section

namespace Tessella.Proofs.GilbreathTowers

open Finset
open Tessella.Exact.Gilbreath Tessella.Proofs.Gilbreath Tessella.Proofs.GilbreathWindow
  Tessella.Proofs.GilbreathFolds

theorem absDiff_eq (x y : ℕ) : absDiff x y = (x - y) + (y - x) := by
  unfold absDiff; split <;> omega

/-! ## Triangles and inheritance (CHT Lemma 3.7) -/

/-- The location {lit}`(i, j)` lies in the triangle whose top block is {lit}`(i₀, j₀) + [L]`. -/
def InTriangle (i₀ j₀ L i j : ℕ) : Prop := i₀ ≤ i ∧ j₀ ≤ j ∧ j + i < j₀ + i₀ + L

theorem inTriangle_top {i₀ j₀ L h : ℕ} (hh : h < L) : InTriangle i₀ j₀ L i₀ (j₀ + h) := by
  unfold InTriangle; omega

theorem inTriangle_bottom {i₀ j₀ L : ℕ} (hL : 1 ≤ L) : InTriangle i₀ j₀ L (i₀ + L - 1) j₀ := by
  unfold InTriangle; omega

/-- A property of values closed under {lit}`absDiff` passes from the top block of a
triangle to the whole triangle. -/
theorem triangle_closed (a : ℕ → ℕ) (P : ℕ → Prop) (hP : ∀ x y, P x → P y → P (absDiff x y))
    {i₀ j₀ L : ℕ} (htop : ∀ h < L, P (val a i₀ (j₀ + h))) :
    ∀ i j, InTriangle i₀ j₀ L i j → P (val a i j) := by
  have aux : ∀ t j, j₀ ≤ j → j + (i₀ + t) < j₀ + i₀ + L → P (val a (i₀ + t) j) := by
    intro t
    induction t with
    | zero =>
      intro j hj1 hj2
      have h := htop (j - j₀) (by omega)
      rwa [show j₀ + (j - j₀) = j by omega] at h
    | succ t ih =>
      intro j hj1 hj2
      rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega, val_succ]
      exact hP _ _ (ih j hj1 (by omega)) (ih (j + 1) (by omega) (by omega))
  intro i j ⟨hi, hj1, hj2⟩
  have h := aux (i - i₀) j hj1 (by omega)
  rwa [show i₀ + (i - i₀) = i by omega] at h

/-- CHT Lemma 3.7(ii): a top block bounded by {lit}`d` bounds the triangle. -/
theorem triangle_le (a : ℕ → ℕ) {i₀ j₀ L d : ℕ} (htop : ∀ h < L, val a i₀ (j₀ + h) ≤ d) :
    ∀ i j, InTriangle i₀ j₀ L i j → val a i j ≤ d :=
  triangle_closed a (· ≤ d) (fun _ _ hx hy => absDiff_le hx hy) htop

/-- CHT Lemma 3.7(iii): a top block valued in {lit}`{0, d}` makes the triangle so valued. -/
theorem triangle_zero_or (a : ℕ → ℕ) {i₀ j₀ L d : ℕ}
    (htop : ∀ h < L, val a i₀ (j₀ + h) = 0 ∨ val a i₀ (j₀ + h) = d) :
    ∀ i j, InTriangle i₀ j₀ L i j → val a i j = 0 ∨ val a i j = d :=
  triangle_closed a (fun x => x = 0 ∨ x = d)
    (fun x y hx hy => by rw [twoValued_xor hx hy]; split <;> simp) htop

/-! ## Parentage (CHT Lemma 3.8) -/

theorem mod_eq_of_absDiff {x y d : ℕ} (hd : 1 ≤ d) (h : absDiff x y = 0 ∨ absDiff x y = d) :
    x % d = y % d := by
  rw [absDiff_eq] at h
  rcases h with h | h
  · rw [show x = y by omega]
  · rcases le_total x y with hxy | hyx
    · rw [show y = x + d by omega, Nat.add_mod_right]
    · rw [show x = y + d by omega, Nat.add_mod_right]

/-- CHT Lemma 3.8. If the block {lit}`(i + 1, j) + [len]` is {lit}`{0, d}`-valued and attains
{lit}`d`, its parent {lit}`(i, j) + [len + 1]` is {lit}`{0, d}`-valued attaining both values, or
{lit}`{c, c + d}`-valued with {lit}`0 < c < d` attaining both, or attains a value at least
{lit}`2d`. -/
theorem parentage (a : ℕ → ℕ) (i j len d : ℕ) (hd : 1 ≤ d)
    (hzd : ∀ h < len, val a (i + 1) (j + h) = 0 ∨ val a (i + 1) (j + h) = d)
    (hat : ∃ h < len, val a (i + 1) (j + h) = d) :
    ((∀ h < len + 1, val a i (j + h) = 0 ∨ val a i (j + h) = d) ∧
      (∃ h < len + 1, val a i (j + h) = 0) ∧ (∃ h < len + 1, val a i (j + h) = d)) ∨
    (∃ c, 0 < c ∧ c < d ∧
      (∀ h < len + 1, val a i (j + h) = c ∨ val a i (j + h) = c + d) ∧
      (∃ h < len + 1, val a i (j + h) = c) ∧ (∃ h < len + 1, val a i (j + h) = c + d)) ∨
    (∃ h < len + 1, 2 * d ≤ val a i (j + h)) := by
  by_cases h2d : ∃ h < len + 1, 2 * d ≤ val a i (j + h)
  · exact Or.inr (Or.inr h2d)
  · simp only [not_exists, not_and, not_le] at h2d
    set c := val a i j % d
    have hc_lt : c < d := Nat.mod_lt _ (by omega)
    have hmod : ∀ h < len + 1, val a i (j + h) % d = c := by
      intro h
      induction h with
      | zero => intro _; simp [c]
      | succ h ih =>
        intro hh
        have hprev := ih (by omega)
        have hstep := hzd h (by omega)
        rw [val_succ] at hstep
        have heq := mod_eq_of_absDiff hd hstep
        rw [show j + (h + 1) = j + h + 1 by omega]
        exact heq.symm.trans hprev
    have hvals : ∀ h < len + 1, val a i (j + h) = c ∨ val a i (j + h) = c + d := by
      intro h hh
      have hlt := h2d h hh
      have hm := hmod h hh
      have hdiv := Nat.div_add_mod (val a i (j + h)) d
      have hq : val a i (j + h) / d < 2 := Nat.div_lt_of_lt_mul (by omega)
      interval_cases (val a i (j + h) / d)
      · left; omega
      · right; omega
    obtain ⟨h₀, hh₀, hd₀⟩ := hat
    rw [val_succ] at hd₀
    have hv0 := hvals h₀ (by omega)
    have hv1 := hvals (h₀ + 1) (by omega)
    rw [show j + (h₀ + 1) = j + h₀ + 1 by omega] at hv1
    have hbot : (∃ h < len + 1, val a i (j + h) = c) ∧
        (∃ h < len + 1, val a i (j + h) = c + d) := by
      rw [absDiff_eq] at hd₀
      rcases hv0 with hv0 | hv0 <;> rcases hv1 with hv1 | hv1
      · omega
      · exact ⟨⟨h₀, by omega, hv0⟩,
          ⟨h₀ + 1, by omega, by rwa [show j + (h₀ + 1) = j + h₀ + 1 by omega]⟩⟩
      · exact ⟨⟨h₀ + 1, by omega, by rwa [show j + (h₀ + 1) = j + h₀ + 1 by omega]⟩,
          ⟨h₀, by omega, hv0⟩⟩
      · omega
    by_cases hc0 : c = 0
    · left
      rw [hc0, zero_add] at hvals hbot
      exact ⟨hvals, hbot.1, hbot.2⟩
    · right; left
      exact ⟨c, by omega, hc_lt, hvals, hbot.1, hbot.2⟩

/-- The form of parentage the towers use: the parent stays {lit}`{0, d}`-valued and attains
{lit}`d`, or it attains a value above {lit}`d`. -/
theorem parentage_up (a : ℕ → ℕ) (i j len d : ℕ) (hd : 1 ≤ d)
    (hzd : ∀ h < len, val a (i + 1) (j + h) = 0 ∨ val a (i + 1) (j + h) = d)
    (hat : ∃ h < len, val a (i + 1) (j + h) = d) :
    ((∀ h < len + 1, val a i (j + h) = 0 ∨ val a i (j + h) = d) ∧
      (∃ h < len + 1, val a i (j + h) = d)) ∨
    (∃ h < len + 1, d < val a i (j + h)) := by
  rcases parentage a i j len d hd hzd hat with
    ⟨h1, _, h3⟩ | ⟨c, hc0, _, _, _, ⟨h, hh, hval⟩⟩ | ⟨h, hh, h2d⟩
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr ⟨h, hh, by omega⟩
  · exact Or.inr ⟨h, hh, by omega⟩

/-! ## Towers (CHT Definition 3.12) -/

/-- A tower of complexity {lit}`D` in the triangle with top block {lit}`(i₀, j₀) + [L₀]`:
triangles {lit}`s = 0, …, k - 1` with top blocks {lit}`(depth s, left s) + [len s]` and values
{lit}`2 ≤ d 0 < … < d (k - 1) ≤ D`. The first has the bottom vertex of the big triangle, each
next one has its bottom vertex in the parent of the previous top block, and the last top
block lies in the big top block. -/
structure Tower (i₀ j₀ L₀ D : ℕ) where
  k : ℕ
  hk : 1 ≤ k
  d : Fin k → ℕ
  depth : Fin k → ℕ
  left : Fin k → ℕ
  len : Fin k → ℕ
  d_ge : ∀ s, 2 ≤ d s
  d_le : ∀ s, d s ≤ D
  d_mono : StrictMono d
  len_pos : ∀ s, 1 ≤ len s
  inside : ∀ s, i₀ ≤ depth s ∧ j₀ ≤ left s ∧ left s + depth s + len s ≤ j₀ + i₀ + L₀
  base_depth : depth ⟨0, hk⟩ + len ⟨0, hk⟩ = i₀ + L₀
  base_left : left ⟨0, hk⟩ = j₀
  step_depth : ∀ (s : ℕ) (hs : s + 1 < k),
    depth ⟨s + 1, hs⟩ + len ⟨s + 1, hs⟩ = depth ⟨s, by omega⟩
  step_left : ∀ (s : ℕ) (hs : s + 1 < k),
    left ⟨s, by omega⟩ ≤ left ⟨s + 1, hs⟩ ∧
    left ⟨s + 1, hs⟩ ≤ left ⟨s, by omega⟩ + len ⟨s, by omega⟩
  top : depth ⟨k - 1, by omega⟩ = i₀

/-- A tower is attained when each top block is {lit}`{0, d s}`-valued and attains {lit}`d s`. -/
def Tower.Attained {i₀ j₀ L₀ D : ℕ} (a : ℕ → ℕ) (T : Tower i₀ j₀ L₀ D) : Prop :=
  ∀ s : Fin T.k,
    (∀ h < T.len s, val a (T.depth s) (T.left s + h) = 0 ∨
      val a (T.depth s) (T.left s + h) = T.d s) ∧
    (∃ h < T.len s, val a (T.depth s) (T.left s + h) = T.d s)

theorem Tower.attained_triangle {i₀ j₀ L₀ D : ℕ} {a : ℕ → ℕ} {T : Tower i₀ j₀ L₀ D}
    (hat : T.Attained a) (s : Fin T.k) :
    ∀ i j, InTriangle (T.depth s) (T.left s) (T.len s) i j → val a i j = 0 ∨ val a i j = T.d s :=
  triangle_zero_or a (hat s).1

/-- The side lengths of the triangles of a tower add up to the side length of the big one. -/
theorem Tower.sum_len {i₀ j₀ L₀ D : ℕ} (T : Tower i₀ j₀ L₀ D) : ∑ s : Fin T.k, T.len s = L₀ := by
  let f : ℕ → ℕ := fun s => if h : s < T.k then T.len ⟨s, h⟩ else 0
  have hsum : ∀ m (hm : m < T.k), (∑ s ∈ range (m + 1), f s) + T.depth ⟨m, hm⟩ = i₀ + L₀ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hb := T.base_depth
      rw [zero_add, range_one, sum_singleton]
      have hf0 : f 0 = T.len ⟨0, hm⟩ := by simp [f, hm]
      rw [hf0]
      omega
    | succ m ih =>
      intro hm
      rw [sum_range_succ]
      have hfm : f (m + 1) = T.len ⟨m + 1, hm⟩ := by simp [f, hm]
      rw [hfm]
      have hprev := ih (by omega)
      have hst := T.step_depth m hm
      omega
  have hfin : ∑ s : Fin T.k, T.len s = ∑ s ∈ range T.k, f s := by
    rw [← Fin.sum_univ_eq_sum_range f T.k]
    refine sum_congr rfl (fun s _ => ?_)
    simp [f]
  have hk1 : T.k - 1 + 1 = T.k := by have := T.hk; omega
  have hlast := hsum (T.k - 1) (by omega)
  rw [hk1, ← hfin, T.top] at hlast
  omega

/-- The height is at most {lit}`D + 1 - d 0`, in particular at most {lit}`D`. -/
theorem Tower.height_le {i₀ j₀ L₀ D : ℕ} (T : Tower i₀ j₀ L₀ D) : T.k + T.d ⟨0, T.hk⟩ ≤ D + 1 := by
  have hmono : ∀ (s : ℕ) (hs : s < T.k), T.d ⟨0, T.hk⟩ + s ≤ T.d ⟨s, hs⟩ := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have h1 := ih (by omega)
      have h2 : T.d ⟨s, by omega⟩ < T.d ⟨s + 1, hs⟩ := T.d_mono (by change s < s + 1; omega)
      omega
  have hk := T.hk
  have hlast := hmono (T.k - 1) (by omega)
  have hle := T.d_le ⟨T.k - 1, by omega⟩
  omega

/-! ## An attained tower exists (CHT Lemma 3.13) -/

/-- Climb a {lit}`{0, d}`-valued block inside the big triangle as far as parentage allows:
either the climb reaches depth {lit}`i₀`, or it stops at a block whose parent attains a value
above {lit}`d`. -/
theorem climb (a : ℕ → ℕ) (i₀ j₀ L₀ d : ℕ) (hd : 1 ≤ d) :
    ∀ t i j len, i = i₀ + t → 1 ≤ len →
      j₀ ≤ j → j + i + len ≤ j₀ + i₀ + L₀ →
      (∀ h < len, val a i (j + h) = 0 ∨ val a i (j + h) = d) →
      (∃ h < len, val a i (j + h) = d) →
      ∃ i' len', i₀ ≤ i' ∧ i' ≤ i ∧ i' + len' = i + len ∧ 1 ≤ len' ∧
        (∀ h < len', val a i' (j + h) = 0 ∨ val a i' (j + h) = d) ∧
        (∃ h < len', val a i' (j + h) = d) ∧
        (i' = i₀ ∨ (i₀ < i' ∧ ∃ h < len' + 1, d < val a (i' - 1) (j + h))) := by
  intro t
  induction t with
  | zero =>
    intro i j len hi hlen hj1 hj2 hzd hat
    exact ⟨i, len, by omega, le_refl i, rfl, hlen, hzd, hat, Or.inl (by omega)⟩
  | succ t ih =>
    intro i j len hi hlen hj1 hj2 hzd hat
    have hi1 : i = (i₀ + t) + 1 := by omega
    rw [hi1] at hzd hat
    rcases parentage_up a (i₀ + t) j len d hd hzd hat with ⟨hzd', hat'⟩ | ⟨h', hh', hd'⟩
    · obtain ⟨i', len', h1, h2, h3, h4, h5, h6, h7⟩ :=
        ih (i₀ + t) j (len + 1) rfl (by omega) hj1 (by omega) hzd' hat'
      exact ⟨i', len', h1, by omega, by omega, h4, h5, h6, h7⟩
    · refine ⟨i, len, by omega, le_refl i, rfl, hlen, ?_, ?_, Or.inr ⟨by omega, h', hh', ?_⟩⟩
      · rwa [hi1]
      · rwa [hi1]
      · rwa [show i - 1 = i₀ + t by omega]

/-- The one-triangle tower. -/
def Tower.single {i₀ j₀ L₀ D d i' len' : ℕ} (hge : 2 ≤ d) (hle : d ≤ D) (hi : i₀ ≤ i')
    (hlen : 1 ≤ len') (hsum : i' + len' = i₀ + L₀) (htop : i' = i₀) : Tower i₀ j₀ L₀ D where
  k := 1
  hk := le_refl 1
  d := fun _ => d
  depth := fun _ => i'
  left := fun _ => j₀
  len := fun _ => len'
  d_ge := fun _ => hge
  d_le := fun _ => hle
  d_mono := fun x y h => by
    have := x.isLt; have := y.isLt; have : x.val < y.val := h; omega
  len_pos := fun _ => hlen
  inside := fun _ => ⟨hi, le_refl j₀, by omega⟩
  base_depth := hsum
  base_left := rfl
  step_depth := fun _ hs => by omega
  step_left := fun _ hs => by omega
  top := htop

theorem existsTower_aux (a : ℕ → ℕ) (D : ℕ) :
    ∀ rem, ∀ i₀ j₀ L₀, 1 ≤ L₀ →
      (∀ i j, InTriangle i₀ j₀ L₀ i j → val a i j ≤ D) →
      2 ≤ val a (i₀ + L₀ - 1) j₀ →
      D - val a (i₀ + L₀ - 1) j₀ ≤ rem →
      ∃ T : Tower i₀ j₀ L₀ D, T.Attained a ∧ T.d ⟨0, T.hk⟩ = val a (i₀ + L₀ - 1) j₀ := by
  intro rem
  induction rem with
  | zero =>
    intro i₀ j₀ L₀ hlen hle hge hrem
    set d₁ := val a (i₀ + L₀ - 1) j₀
    have hd₁_le : d₁ ≤ D := hle _ _ (inTriangle_bottom hlen)
    obtain ⟨i', len', hi1, hi2, hilen, hlen', hzd', hat', hfim⟩ :=
      climb a i₀ j₀ L₀ d₁ (by omega) (L₀ - 1) (i₀ + L₀ - 1) j₀ 1
        (by omega) (le_refl 1) (le_refl j₀) (by omega)
        (fun h hh => Or.inr (by rw [show h = 0 by omega, add_zero]))
        ⟨0, by omega, by rw [add_zero]⟩
    have hi0 : i' = i₀ := by
      rcases hfim with h | ⟨hgt, h, hh, hd'⟩
      · exact h
      · have hnt : InTriangle i₀ j₀ L₀ (i' - 1) (j₀ + h) := by unfold InTriangle; omega
        have := hle _ _ hnt
        omega
    exact ⟨Tower.single hge hd₁_le hi1 hlen' (by omega) hi0, fun _ => ⟨hzd', hat'⟩, rfl⟩
  | succ rem ih =>
    intro i₀ j₀ L₀ hlen hle hge hrem
    set d₁ := val a (i₀ + L₀ - 1) j₀
    have hd₁_le : d₁ ≤ D := hle _ _ (inTriangle_bottom hlen)
    obtain ⟨i', len', hi1, hi2, hilen, hlen', hzd', hat', hfim⟩ :=
      climb a i₀ j₀ L₀ d₁ (by omega) (L₀ - 1) (i₀ + L₀ - 1) j₀ 1
        (by omega) (le_refl 1) (le_refl j₀) (by omega)
        (fun h hh => Or.inr (by rw [show h = 0 by omega, add_zero]))
        ⟨0, by omega, by rw [add_zero]⟩
    rcases hfim with hi0 | ⟨hi'_gt, h₂, hh₂, hd₂⟩
    · exact ⟨Tower.single hge hd₁_le hi1 hlen' (by omega) hi0, fun _ => ⟨hzd', hat'⟩, rfl⟩
    · set len₂ := i' - i₀
      have hlen₂ : 1 ≤ len₂ := by omega
      have hfundo₂ : i₀ + len₂ - 1 = i' - 1 := by omega
      have hsub_in : ∀ i j, InTriangle i₀ (j₀ + h₂) len₂ i j → InTriangle i₀ j₀ L₀ i j := by
        intro i j ⟨x, y, z⟩
        unfold InTriangle; omega
      have hge₂ : 2 ≤ val a (i₀ + len₂ - 1) (j₀ + h₂) := by rw [hfundo₂]; omega
      have hrem₂ : D - val a (i₀ + len₂ - 1) (j₀ + h₂) ≤ rem := by rw [hfundo₂]; omega
      obtain ⟨T₂, hT₂_at, hT₂_d0⟩ :=
        ih i₀ (j₀ + h₂) len₂ hlen₂ (fun i j hij => hle i j (hsub_in i j hij)) hge₂ hrem₂
      have hd₁_lt_d₂ : d₁ < T₂.d ⟨0, T₂.hk⟩ := by rw [hT₂_d0, hfundo₂]; exact hd₂
      refine ⟨{
        k := T₂.k + 1
        hk := by omega
        d := fun s => if h : s.val = 0 then d₁ else T₂.d ⟨s.val - 1, by omega⟩
        depth := fun s => if h : s.val = 0 then i' else T₂.depth ⟨s.val - 1, by omega⟩
        left := fun s => if h : s.val = 0 then j₀ else T₂.left ⟨s.val - 1, by omega⟩
        len := fun s => if h : s.val = 0 then len' else T₂.len ⟨s.val - 1, by omega⟩
        d_ge := fun s => by split_ifs with h; exact hge; exact T₂.d_ge _
        d_le := fun s => by split_ifs with h; exact hd₁_le; exact T₂.d_le _
        d_mono := by
          intro x y hxy
          have hxy' : x.val < y.val := hxy
          by_cases hx : x.val = 0
          · have hy : y.val ≠ 0 := by omega
            simp only [hx, hy, ↓reduceDIte]
            have hle2 : T₂.d ⟨0, T₂.hk⟩ ≤ T₂.d ⟨y.val - 1, by omega⟩ :=
              T₂.d_mono.monotone (by change 0 ≤ y.val - 1; omega)
            omega
          · have hy : y.val ≠ 0 := by omega
            simp only [hx, hy, ↓reduceDIte]
            exact T₂.d_mono (by change x.val - 1 < y.val - 1; omega)
        len_pos := fun s => by split_ifs with h; exact hlen'; exact T₂.len_pos _
        inside := fun s => by
          split_ifs with h
          · exact ⟨hi1, le_refl j₀, by omega⟩
          · obtain ⟨x, y, z⟩ := T₂.inside ⟨s.val - 1, by omega⟩
            exact ⟨x, by omega, by omega⟩
        base_depth := by dsimp; omega
        base_left := by dsimp
        step_depth := by
          intro s hs
          by_cases hs0 : s = 0
          · subst hs0
            simp only [show (0 : ℕ) + 1 ≠ 0 by omega, ↓reduceDIte,
              show 0 + 1 - 1 = 0 by omega]
            have := T₂.base_depth
            omega
          · simp only [show s + 1 ≠ 0 by omega, hs0, ↓reduceDIte,
              show s + 1 - 1 = (s - 1) + 1 by omega]
            exact T₂.step_depth (s - 1) (by omega)
        step_left := by
          intro s hs
          by_cases hs0 : s = 0
          · subst hs0
            simp only [show (0 : ℕ) + 1 ≠ 0 by omega, ↓reduceDIte,
              show 0 + 1 - 1 = 0 by omega]
            have := T₂.base_left
            omega
          · simp only [show s + 1 ≠ 0 by omega, hs0, ↓reduceDIte,
              show s + 1 - 1 = (s - 1) + 1 by omega]
            exact T₂.step_left (s - 1) (by omega)
        top := by
          have hne : T₂.k + 1 - 1 ≠ 0 := by have := T₂.hk; omega
          simp only [hne, ↓reduceDIte]
          have heq : (⟨T₂.k + 1 - 1 - 1, by omega⟩ : Fin T₂.k) = ⟨T₂.k - 1, by omega⟩ :=
            Fin.ext (by show T₂.k + 1 - 1 - 1 = T₂.k - 1; omega)
          rw [heq]
          exact T₂.top
      }, ?_, by simp⟩
      intro s
      by_cases hs0 : s.val = 0
      · simp only [hs0, ↓reduceDIte]
        exact ⟨hzd', hat'⟩
      · have hs_lt : s.val < T₂.k + 1 := s.isLt
        simp only [hs0, ↓reduceDIte]
        exact hT₂_at ⟨s.val - 1, by omega⟩

/-- CHT Lemma 3.13. In a triangle with entries at most {lit}`D` whose bottom vertex is at
least 2, some tower of complexity {lit}`D` is attained, starting from the bottom value. -/
theorem exists_attained_tower (a : ℕ → ℕ) (i₀ j₀ L₀ D : ℕ) (hlen : 1 ≤ L₀)
    (hle : ∀ i j, InTriangle i₀ j₀ L₀ i j → val a i j ≤ D)
    (hbot : 2 ≤ val a (i₀ + L₀ - 1) j₀) :
    ∃ T : Tower i₀ j₀ L₀ D, T.Attained a ∧ T.d ⟨0, T.hk⟩ = val a (i₀ + L₀ - 1) j₀ :=
  existsTower_aux a D (D - val a (i₀ + L₀ - 1) j₀) i₀ j₀ L₀ hlen hle hbot (le_refl _)

/-! ## Towers have large shadow (CHT Lemma 3.14) -/

/-- CHT Lemma 3.14. Every entry {lit}`(i₀, j₀ + h)` of the big top block shares its left
position {lit}`j₀ + h` or its right position {lit}`j₀ + h + i₀` with an entry of the top block of
some triangle of the tower. -/
theorem Tower.shadow {i₀ j₀ L₀ D : ℕ} (T : Tower i₀ j₀ L₀ D) (h : ℕ) (hh : h < L₀) :
    ∃ s : Fin T.k, ∃ j', T.left s ≤ j' ∧ j' < T.left s + T.len s ∧
      (j' = j₀ + h ∨ j' + T.depth s = j₀ + h + i₀) := by
  classical
  set x := j₀ + h
  let S : Finset (Fin T.k) := univ.filter (fun s =>
    T.left s ≤ x ∧ x + i₀ < T.left s + T.depth s + T.len s)
  have h0 : (⟨0, T.hk⟩ : Fin T.k) ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and]
    have hbj := T.base_left
    have hbi := T.base_depth
    omega
  have hne : S.Nonempty := ⟨⟨0, T.hk⟩, h0⟩
  set smax := S.max' hne
  have hsmax_mem : smax ∈ S := max'_mem S hne
  simp only [S, mem_filter, mem_univ, true_and] at hsmax_mem
  obtain ⟨hL, hR⟩ := hsmax_mem
  by_cases hlast : smax.val + 1 < T.k
  · have hnot : (⟨smax.val + 1, hlast⟩ : Fin T.k) ∉ S := by
      intro hmem
      have hle := le_max' S ⟨smax.val + 1, hlast⟩ hmem
      have : smax.val + 1 ≤ smax.val := hle
      omega
    simp only [S, mem_filter, mem_univ, true_and, not_and_or, not_le, not_lt] at hnot
    have hstepJ := T.step_left smax.val hlast
    have hstepI := T.step_depth smax.val hlast
    have heq : (⟨smax.val, by omega⟩ : Fin T.k) = smax := rfl
    rw [heq] at hstepJ hstepI
    rcases hnot with hgt | hge
    · exact ⟨smax, x, hL, by omega, Or.inl rfl⟩
    · have hlow : T.left smax + T.depth smax ≤ x + i₀ := by omega
      exact ⟨smax, x + i₀ - T.depth smax, by omega, by omega, Or.inr (by omega)⟩
  · have hlt := smax.isLt
    have heq : smax = ⟨T.k - 1, by omega⟩ := by ext; dsimp; omega
    have hI : T.depth smax = i₀ := by rw [heq]; exact T.top
    exact ⟨smax, x, hL, by omega, Or.inl rfl⟩

/-! ## Every top entry is pinned (PF Proposition 2.6 without the count) -/

/-- In an attained tower over the first {lit}`n` entries, every top index {lit}`m < n` shares a
left or right position with an entry {lit}`(I, j)` that is {lit}`{0, d}`-valued for some
{lit}`d ≥ 2` of the tower, and among the values of {lit}`a m` (the others fixed) no two
consecutive ones keep {lit}`(I, j)` in {lit}`{0, d}`. -/
theorem Tower.pins {n D : ℕ} {a : ℕ → ℕ} (T : Tower 0 0 n D) (hT : T.Attained a) {m : ℕ}
    (hm : m < n) :
    ∃ s : Fin T.k, ∃ I j, (j = m ∨ j + I = m) ∧
      (val a I j = 0 ∨ val a I j = T.d s) ∧
      ∀ v, ¬ ((val (replaceAt a m v) I j = 0 ∨ val (replaceAt a m v) I j = T.d s) ∧
        (val (replaceAt a m (v + 1)) I j = 0 ∨ val (replaceAt a m (v + 1)) I j = T.d s)) := by
  obtain ⟨s, j', h1, h2, hor⟩ := T.shadow m hm
  have hval : val a (T.depth s) j' = 0 ∨ val a (T.depth s) j' = T.d s := by
    have := (hT s).1 (j' - T.left s) (by omega)
    rwa [show T.left s + (j' - T.left s) = j' by omega] at this
  refine ⟨s, T.depth s, j', ?_, hval, ?_⟩
  · rcases hor with h | h
    · left; omega
    · right; omega
  · intro v
    rcases hor with h | h
    · obtain rfl : m = j' := by omega
      exact separation_left a m (T.depth s) (T.d s) (T.d_ge s) v
    · obtain rfl : m = j' + T.depth s := by omega
      exact separation_right a j' (T.depth s) (T.d s) (T.d_ge s) v

/-- With entries at most {lit}`D` on the first {lit}`n` positions and an entry at least 2 at the
bottom vertex {lit}`(n - 1, 0)`, every index {lit}`m < n` is pinned: some entry on its left
diagonal or right antidiagonal lies in {lit}`{0, d}` with {lit}`2 ≤ d ≤ D`, and the values of
{lit}`a m` that keep it there form a 2-separated set. -/
theorem pinned_of_large_bottom {a : ℕ → ℕ} {n D : ℕ} (hn : 1 ≤ n) (hD : ∀ t < n, a t ≤ D)
    (hbot : 2 ≤ val a (n - 1) 0) {m : ℕ} (hm : m < n) :
    ∃ d I j, 2 ≤ d ∧ d ≤ D ∧ (j = m ∨ j + I = m) ∧ (val a I j = 0 ∨ val a I j = d) ∧
      ∀ v, ¬ ((val (replaceAt a m v) I j = 0 ∨ val (replaceAt a m v) I j = d) ∧
        (val (replaceAt a m (v + 1)) I j = 0 ∨ val (replaceAt a m (v + 1)) I j = d)) := by
  have hle : ∀ i j, InTriangle 0 0 n i j → val a i j ≤ D :=
    triangle_le a fun h hh => by simpa using hD h hh
  obtain ⟨T, hT, -⟩ := exists_attained_tower a 0 0 n D hn hle (by simpa using hbot)
  obtain ⟨s, I, j, hj, hv, hsep⟩ := T.pins hT hm
  exact ⟨T.d s, I, j, T.d_ge s, T.d_le s, hj, hv, hsep⟩

end Tessella.Proofs.GilbreathTowers
