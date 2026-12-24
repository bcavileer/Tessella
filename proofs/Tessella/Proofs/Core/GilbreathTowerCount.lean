module

public import Tessella.Proofs.Core.GilbreathTowers
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.Exponential

/-!
# Counting towers

Chase, Hunter and Tao's Lemma 4.4 (arXiv 2607.08712): the towers of complexity {lit}`D` in
the triangle over the first {lit}`n` entries number at most {lit}`2^D · C(n + D, D)²`. A tower
of height {lit}`k` is recovered from three subsets of fixed size (its values, the depths of its
top blocks, and their shifted left positions), which gives
{lit}`C(D - 1, k) · C(n - 1, k - 1) · C(n + k - 1, k - 1)` towers of height {lit}`k`.

The proof follows Leonardo Arzeno's {lit}`gilbreath-lean4` (Apache-2.0, commit
{lit}`ea8d7fc686fe9b05ca010d889e6d2b2839fe427a`, file {lit}`Gilbreath/ContagemTorres.lean`),
restated on {lit}`Tessella.Proofs.GilbreathTowers.Tower`.
-/

@[expose] public section

namespace Tessella.Proofs.GilbreathTowers

open Finset


/-- Two towers of the same height with the same data are equal. -/
theorem Tower.ext_of_k {i₀ j₀ L₀ D : ℕ} {T₁ T₂ : Tower i₀ j₀ L₀ D}
    (hk : T₁.k = T₂.k)
    (hd : ∀ (s : ℕ) (h1 : s < T₁.k) (h2 : s < T₂.k), T₁.d ⟨s, h1⟩ = T₂.d ⟨s, h2⟩)
    (hI : ∀ (s : ℕ) (h1 : s < T₁.k) (h2 : s < T₂.k), T₁.depth ⟨s, h1⟩ = T₂.depth ⟨s, h2⟩)
    (hJ : ∀ (s : ℕ) (h1 : s < T₁.k) (h2 : s < T₂.k), T₁.left ⟨s, h1⟩ = T₂.left ⟨s, h2⟩)
    (hL : ∀ (s : ℕ) (h1 : s < T₁.k) (h2 : s < T₂.k), T₁.len ⟨s, h1⟩ = T₂.len ⟨s, h2⟩) :
    T₁ = T₂ := by
  cases T₁; cases T₂
  simp only at hk
  subst hk
  congr 1
  · funext s; exact hd s.val s.isLt s.isLt
  · funext s; exact hI s.val s.isLt s.isLt
  · funext s; exact hJ s.val s.isLt s.isLt
  · funext s; exact hL s.val s.isLt s.isLt

/-- The depths of the top blocks strictly decrease along a tower. -/
theorem Tower.depth_strictAnti {i₀ j₀ L₀ D : ℕ} (T : Tower i₀ j₀ L₀ D) :
    StrictAnti T.depth := by
  have hstep : ∀ (s : ℕ) (hs : s + 1 < T.k), T.depth ⟨s + 1, hs⟩ < T.depth ⟨s, by omega⟩ := by
    intro s hs
    have h1 := T.step_depth s hs
    have h2 := T.len_pos ⟨s + 1, hs⟩
    omega
  intro a b hab
  have haux : ∀ d (s : ℕ) (hs : s + d + 1 < T.k), T.depth ⟨s + d + 1, hs⟩ < T.depth ⟨s, by omega⟩ := by
    intro d
    induction d with
    | zero => intro s hs; exact hstep s hs
    | succ d ih =>
      intro s hs
      exact lt_trans (hstep (s + d + 1) hs) (ih s (by omega))
  have hab' : a.val < b.val := hab
  have h := haux (b.val - a.val - 1) a.val (by omega)
  have heq : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin T.k) = b := by ext; dsimp; omega
  rw [heq] at h
  exact h

/-- The left positions of the top blocks do not decrease along a tower. -/
theorem Tower.left_monotone {i₀ j₀ L₀ D : ℕ} (T : Tower i₀ j₀ L₀ D) :
    Monotone T.left := by
  have hstep : ∀ (s : ℕ) (hs : s + 1 < T.k), T.left ⟨s, by omega⟩ ≤ T.left ⟨s + 1, hs⟩ :=
    fun s hs => (T.step_left s hs).1
  intro a b hab
  have haux : ∀ d (s : ℕ) (hs : s + d < T.k), T.left ⟨s, by omega⟩ ≤ T.left ⟨s + d, hs⟩ := by
    intro d
    induction d with
    | zero => intro s hs; exact le_refl _
    | succ d ih =>
      intro s hs
      exact le_trans (ih s (by omega)) (hstep (s + d) hs)
  have hab' : a.val ≤ b.val := hab
  have h := haux (b.val - a.val) a.val (by omega)
  have heq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin T.k) = b := by ext; dsimp; omega
  rw [heq] at h
  exact h

/-- In a tower over the first {lit}`n` entries, the depths determine the side lengths. -/
theorem Tower.len_det {n D : ℕ} {T₁ T₂ : Tower 0 0 n D} (hk : T₁.k = T₂.k)
    (hI : ∀ (s : ℕ) (h1 : s < T₁.k) (h2 : s < T₂.k), T₁.depth ⟨s, h1⟩ = T₂.depth ⟨s, h2⟩) :
    ∀ (s : ℕ) (h1 : s < T₁.k) (h2 : s < T₂.k), T₁.len ⟨s, h1⟩ = T₂.len ⟨s, h2⟩ := by
  intro s h1 h2
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · have hb1 := T₁.base_depth
    have hb2 := T₂.base_depth
    have hi0 := hI 0 h1 h2
    omega
  · have hs1 := T₁.step_depth (s - 1) (by omega)
    have hs2 := T₂.step_depth (s - 1) (by omega)
    have hi1 := hI (s - 1) (by omega) (by omega)
    have hi2 := hI s h1 h2
    have heq1 : (⟨s - 1 + 1, by omega⟩ : Fin T₁.k) = ⟨s, h1⟩ := by ext; dsimp; omega
    have heq2 : (⟨s - 1 + 1, by omega⟩ : Fin T₂.k) = ⟨s, h2⟩ := by ext; dsimp; omega
    rw [heq1] at hs1; rw [heq2] at hs2
    omega

/-- Two strictly increasing maps {lit}`Fin m → ℕ` with the same image are equal. -/
theorem eq_of_strictMono_image_eq {m : ℕ} {f g : Fin m → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have haux : ∀ (s : ℕ) (hs : s < m), f ⟨s, hs⟩ = g ⟨s, hs⟩ := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs
      have hmem_f : f ⟨s, hs⟩ ∈ Finset.univ.image g := by
        rw [← him]; exact mem_image_of_mem f (mem_univ _)
      obtain ⟨b, _, hgb⟩ := mem_image.1 hmem_f
      have hmem_g : g ⟨s, hs⟩ ∈ Finset.univ.image f := by
        rw [him]; exact mem_image_of_mem g (mem_univ _)
      obtain ⟨a, _, hfa⟩ := mem_image.1 hmem_g
      have hb_ge : s ≤ b.val := by
        by_contra hlt
        have heq := ih b.val (by omega) b.isLt
        have heq' : f ⟨b.val, b.isLt⟩ = g b := heq
        have : f ⟨b.val, b.isLt⟩ < f ⟨s, hs⟩ := hf (by change b.val < s; omega)
        omega
      have ha_ge : s ≤ a.val := by
        by_contra hlt
        have heq := ih a.val (by omega) a.isLt
        have heq' : f a = g ⟨a.val, a.isLt⟩ := heq
        have : g ⟨a.val, a.isLt⟩ < g ⟨s, hs⟩ := hg (by change a.val < s; omega)
        omega
      have h1 : g ⟨s, hs⟩ ≤ f ⟨s, hs⟩ := by
        rw [← hgb]; exact hg.monotone (by change s ≤ b.val; omega)
      have h2 : f ⟨s, hs⟩ ≤ g ⟨s, hs⟩ := by
        rw [← hfa]; exact hf.monotone (by change s ≤ a.val; omega)
      omega
  funext s
  exact haux s.val s.isLt

/-- Encode a tower of height {lit}`k` by three sets of fixed size: its values minus 2,
the depths of its top blocks but the last minus 1, and the left positions of its top blocks
but the first, shifted by their index. -/
noncomputable def Tower.encode (n D k : ℕ) (T : {T : Tower 0 0 n D // T.k = k}) :
    {s : Finset (Fin (D - 1)) // s.card = k} ×
    {s : Finset (Fin (n - 1)) // s.card = k - 1} ×
    {s : Finset (Fin (n + k - 1)) // s.card = k - 1} :=
  let hTk := T.2
  let hk : 1 ≤ k := hTk ▸ T.1.hk
  let fd : Fin k → Fin (D - 1) := fun s =>
    ⟨T.1.d ⟨s.val, by omega⟩ - 2, by
      have h1 := T.1.d_ge ⟨s.val, by omega⟩
      have h2 := T.1.d_le ⟨s.val, by omega⟩
      omega⟩
  let fi : Fin (k - 1) → Fin (n - 1) := fun s =>
    ⟨T.1.depth ⟨s.val, by omega⟩ - 1, by
      have hpos : 0 < T.1.depth ⟨s.val, by omega⟩ := by
        have hlt := Tower.depth_strictAnti T.1 (show (⟨s.val, by omega⟩ : Fin T.1.k) < ⟨T.1.k - 1, by omega⟩ by
          change s.val < T.1.k - 1; omega)
        rw [T.1.top] at hlt
        exact hlt
      have hin := (T.1.inside ⟨s.val, by omega⟩).2.2
      have hL := T.1.len_pos ⟨s.val, by omega⟩
      omega⟩
  let fj : Fin (k - 1) → Fin (n + k - 1) := fun s =>
    ⟨T.1.left ⟨s.val + 1, by omega⟩ + s.val, by
      have hin := (T.1.inside ⟨s.val + 1, by omega⟩).2.2
      have hL := T.1.len_pos ⟨s.val + 1, by omega⟩
      omega⟩
  (⟨univ.image fd, by
      rw [card_image_of_injective _ (fun a b h => by
        have hv : T.1.d ⟨a.val, by omega⟩ - 2 = T.1.d ⟨b.val, by omega⟩ - 2 := congrArg Fin.val h
        have ha := T.1.d_ge ⟨a.val, by omega⟩
        have hb := T.1.d_ge ⟨b.val, by omega⟩
        have heq := T.1.d_mono.injective (show T.1.d ⟨a.val, by omega⟩ = T.1.d ⟨b.val, by omega⟩ by omega)
        exact Fin.ext (congrArg (Fin.val : Fin T.1.k → ℕ) heq)), card_univ, Fintype.card_fin]⟩,
   ⟨univ.image fi, by
      rw [card_image_of_injective _ (fun a b h => by
        have hv : T.1.depth ⟨a.val, by omega⟩ - 1 = T.1.depth ⟨b.val, by omega⟩ - 1 := congrArg Fin.val h
        have ha : 0 < T.1.depth ⟨a.val, by omega⟩ := by
          have hlt := Tower.depth_strictAnti T.1 (show (⟨a.val, by omega⟩ : Fin T.1.k) < ⟨T.1.k - 1, by omega⟩ by
            change a.val < T.1.k - 1; omega)
          rw [T.1.top] at hlt; exact hlt
        have hb : 0 < T.1.depth ⟨b.val, by omega⟩ := by
          have hlt := Tower.depth_strictAnti T.1 (show (⟨b.val, by omega⟩ : Fin T.1.k) < ⟨T.1.k - 1, by omega⟩ by
            change b.val < T.1.k - 1; omega)
          rw [T.1.top] at hlt; exact hlt
        have heq := (Tower.depth_strictAnti T.1).injective
          (show T.1.depth ⟨a.val, by omega⟩ = T.1.depth ⟨b.val, by omega⟩ by omega)
        exact Fin.ext (congrArg (Fin.val : Fin T.1.k → ℕ) heq)), card_univ, Fintype.card_fin]⟩,
   ⟨univ.image fj, by
      rw [card_image_of_injective _ (fun a b h => by
        have hv : T.1.left ⟨a.val + 1, by omega⟩ + a.val = T.1.left ⟨b.val + 1, by omega⟩ + b.val :=
          congrArg Fin.val h
        rcases lt_trichotomy a.val b.val with hlt | heq | hgt
        · have hm := Tower.left_monotone T.1 (show (⟨a.val + 1, by omega⟩ : Fin T.1.k) ≤ ⟨b.val + 1, by omega⟩ by
            change a.val + 1 ≤ b.val + 1; omega)
          omega
        · exact Fin.ext heq
        · have hm := Tower.left_monotone T.1 (show (⟨b.val + 1, by omega⟩ : Fin T.1.k) ≤ ⟨a.val + 1, by omega⟩ by
            change b.val + 1 ≤ a.val + 1; omega)
          omega), card_univ, Fintype.card_fin]⟩)

/-- The encoding is injective. -/
theorem Tower.encode_injective (n D k : ℕ) : Function.Injective (Tower.encode n D k) := by
  intro ⟨T₁, hk₁⟩ ⟨T₂, hk₂⟩ h
  have hk_eq : T₁.k = T₂.k := hk₁.trans hk₂.symm
  have hk1 : 1 ≤ k := hk₁ ▸ T₁.hk
  have h1 := congrArg (fun p => p.1.1.image Fin.val) h
  have h2 := congrArg (fun p => p.2.1.1.image Fin.val) h
  have h3 := congrArg (fun p => p.2.2.1.image Fin.val) h
  simp only [Tower.encode, Finset.image_image] at h1 h2 h3
  -- 1. Recover d
  have hd_eq : ∀ (s : ℕ) (hs1 : s < T₁.k) (hs2 : s < T₂.k), T₁.d ⟨s, hs1⟩ = T₂.d ⟨s, hs2⟩ := by
    have hsm1 : StrictMono (fun s : Fin k => T₁.d ⟨s.val, by omega⟩ - 2) := fun a b hab => by
      dsimp only
      have hlt := T₁.d_mono (show (⟨a.val, by omega⟩ : Fin T₁.k) < ⟨b.val, by omega⟩ by exact hab)
      have ha := T₁.d_ge ⟨a.val, by omega⟩; omega
    have hsm2 : StrictMono (fun s : Fin k => T₂.d ⟨s.val, by omega⟩ - 2) := fun a b hab => by
      dsimp only
      have hlt := T₂.d_mono (show (⟨a.val, by omega⟩ : Fin T₂.k) < ⟨b.val, by omega⟩ by exact hab)
      have ha := T₂.d_ge ⟨a.val, by omega⟩; omega
    have hfun := eq_of_strictMono_image_eq hsm1 hsm2 h1
    intro s hs1 hs2
    have hval := congrFun hfun ⟨s, by omega⟩
    dsimp at hval
    have ha := T₁.d_ge ⟨s, hs1⟩; have hb := T₂.d_ge ⟨s, hs2⟩
    omega
  -- 2. Recover depth
  have hI_eq : ∀ (s : ℕ) (hs1 : s < T₁.k) (hs2 : s < T₂.k), T₁.depth ⟨s, hs1⟩ = T₂.depth ⟨s, hs2⟩ := by
    let rev1 : Fin (k - 1) → ℕ := fun s => T₁.depth ⟨k - 2 - s.val, by omega⟩ - 1
    let rev2 : Fin (k - 1) → ℕ := fun s => T₂.depth ⟨k - 2 - s.val, by omega⟩ - 1
    have hpos1 : ∀ (t : ℕ) (ht : t < k - 1), 0 < T₁.depth ⟨t, by omega⟩ := fun t ht => by
      have hlt := Tower.depth_strictAnti T₁ (show (⟨t, by omega⟩ : Fin T₁.k) < ⟨T₁.k - 1, by omega⟩ by
        change t < T₁.k - 1; omega)
      rw [T₁.top] at hlt; exact hlt
    have hpos2 : ∀ (t : ℕ) (ht : t < k - 1), 0 < T₂.depth ⟨t, by omega⟩ := fun t ht => by
      have hlt := Tower.depth_strictAnti T₂ (show (⟨t, by omega⟩ : Fin T₂.k) < ⟨T₂.k - 1, by omega⟩ by
        change t < T₂.k - 1; omega)
      rw [T₂.top] at hlt; exact hlt
    have hsm1 : StrictMono rev1 := fun a b hab => by
      have ha_lt : a.val < k - 1 := a.isLt
      have hb_lt : b.val < k - 1 := b.isLt
      have hab' : a.val < b.val := hab
      have hsub_lt : k - 2 - b.val < k - 2 - a.val := by omega
      have hlt := Tower.depth_strictAnti T₁ (show (⟨k - 2 - b.val, by omega⟩ : Fin T₁.k) < ⟨k - 2 - a.val, by omega⟩ from hsub_lt)
      have hp := hpos1 (k - 2 - a.val) (by omega)
      dsimp only [rev1]; omega
    have hsm2 : StrictMono rev2 := fun a b hab => by
      have ha_lt : a.val < k - 1 := a.isLt
      have hb_lt : b.val < k - 1 := b.isLt
      have hab' : a.val < b.val := hab
      have hsub_lt : k - 2 - b.val < k - 2 - a.val := by omega
      have hlt := Tower.depth_strictAnti T₂ (show (⟨k - 2 - b.val, by omega⟩ : Fin T₂.k) < ⟨k - 2 - a.val, by omega⟩ from hsub_lt)
      have hp := hpos2 (k - 2 - a.val) (by omega)
      dsimp only [rev2]; omega
    have him_eq : univ.image rev1 = univ.image rev2 := by
      have hrev_im : ∀ (f : Fin (k - 1) → ℕ),
          univ.image (fun s : Fin (k - 1) => f ⟨k - 2 - s.val, by omega⟩) = univ.image f := by
        intro f; ext x; simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨s, rfl⟩; exact ⟨⟨k - 2 - s.val, by omega⟩, rfl⟩
        · rintro ⟨s, rfl⟩; refine ⟨⟨k - 2 - s.val, by omega⟩, ?_⟩
          congr 1; ext; dsimp; have := s.isLt; omega
      have h1' := hrev_im (fun s : Fin (k - 1) => T₁.depth ⟨s.val, by omega⟩ - 1)
      have h2' := hrev_im (fun s : Fin (k - 1) => T₂.depth ⟨s.val, by omega⟩ - 1)
      exact h1'.trans (h2.trans h2'.symm)
    have hfun := eq_of_strictMono_image_eq hsm1 hsm2 him_eq
    intro s hs1 hs2
    by_cases hlast : s = k - 1
    · have he1 : (⟨s, hs1⟩ : Fin T₁.k) = ⟨T₁.k - 1, by omega⟩ := by ext; dsimp; omega
      have he2 : (⟨s, hs2⟩ : Fin T₂.k) = ⟨T₂.k - 1, by omega⟩ := by ext; dsimp; omega
      rw [he1, he2, T₁.top, T₂.top]
    · have hval := congrFun hfun ⟨k - 2 - s, by omega⟩
      dsimp [rev1, rev2] at hval
      have hkk : k - 2 - (k - 2 - s) = s := by omega
      have he1 : (⟨k - 2 - (k - 2 - s), by omega⟩ : Fin T₁.k) = ⟨s, hs1⟩ := by ext; dsimp; omega
      have he2 : (⟨k - 2 - (k - 2 - s), by omega⟩ : Fin T₂.k) = ⟨s, hs2⟩ := by ext; dsimp; omega
      rw [he1, he2] at hval
      have hp1 := hpos1 s (by omega); have hp2 := hpos2 s (by omega)
      omega
  -- 3. Recover left
  have hJ_eq : ∀ (s : ℕ) (hs1 : s < T₁.k) (hs2 : s < T₂.k), T₁.left ⟨s, hs1⟩ = T₂.left ⟨s, hs2⟩ := by
    have hsm1 : StrictMono (fun s : Fin (k - 1) => T₁.left ⟨s.val + 1, by omega⟩ + s.val) := fun a b hab => by
      dsimp only
      have ha_lt := a.isLt; have hb_lt := b.isLt; have hab' : a.val < b.val := hab
      have hm := Tower.left_monotone T₁ (show (⟨a.val + 1, by omega⟩ : Fin T₁.k) ≤ ⟨b.val + 1, by omega⟩ by
        change a.val + 1 ≤ b.val + 1; omega)
      omega
    have hsm2 : StrictMono (fun s : Fin (k - 1) => T₂.left ⟨s.val + 1, by omega⟩ + s.val) := fun a b hab => by
      dsimp only
      have ha_lt := a.isLt; have hb_lt := b.isLt; have hab' : a.val < b.val := hab
      have hm := Tower.left_monotone T₂ (show (⟨a.val + 1, by omega⟩ : Fin T₂.k) ≤ ⟨b.val + 1, by omega⟩ by
        change a.val + 1 ≤ b.val + 1; omega)
      omega
    have hfun := eq_of_strictMono_image_eq hsm1 hsm2 h3
    intro s hs1 hs2
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · have hb1 := T₁.base_left; have hb2 := T₂.base_left; exact hb1.trans hb2.symm
    · have hval := congrFun hfun ⟨s - 1, by omega⟩
      dsimp at hval
      have he1 : (⟨s - 1 + 1, by omega⟩ : Fin T₁.k) = ⟨s, hs1⟩ := by ext; dsimp; omega
      have he2 : (⟨s - 1 + 1, by omega⟩ : Fin T₂.k) = ⟨s, hs2⟩ := by ext; dsimp; omega
      rw [he1, he2] at hval
      omega
  -- 4. Recover len
  have hL_eq := Tower.len_det hk_eq hI_eq
  exact Subtype.ext (Tower.ext_of_k hk_eq hd_eq hI_eq hJ_eq hL_eq)

/-- CHT Lemma 4.4 by height: there are at most
{lit}`C(D - 1, k) · C(n - 1, k - 1) · C(n + k - 1, k - 1)` towers of height {lit}`k`. -/
theorem card_towers_height_le (n D k : ℕ) :
    Finite {T : Tower 0 0 n D // T.k = k} ∧
    Nat.card {T : Tower 0 0 n D // T.k = k} ≤
      (D - 1).choose k * (n - 1).choose (k - 1) * (n + k - 1).choose (k - 1) := by
  have hfin : Finite {T : Tower 0 0 n D // T.k = k} :=
    Finite.of_injective (Tower.encode n D k) (Tower.encode_injective n D k)
  refine ⟨hfin, ?_⟩
  have hle := Nat.card_le_card_of_injective (Tower.encode n D k) (Tower.encode_injective n D k)
  rw [Nat.card_prod, Nat.card_prod] at hle
  have hcard : ∀ (m r : ℕ), Nat.card {s : Finset (Fin m) // s.card = r} = m.choose r := by
    intro m r
    rw [Nat.card_eq_fintype_card]
    have e : {s : Finset (Fin m) // s.card = r} ≃ (univ : Finset (Fin m)).powersetCard r :=
      Equiv.subtypeEquivRight (fun s => by simp [mem_powersetCard])
    rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  rw [hcard, hcard, hcard] at hle
  linarith

/-- Every tower of complexity {lit}`D` has height at most {lit}`D`. -/
theorem Tower.k_le {n D : ℕ} (T : Tower 0 0 n D) : T.k ≤ D := by
  have h1 := Tower.height_le T
  have h2 := T.d_ge ⟨0, T.hk⟩
  omega

/-- CHT Lemma 4.4: the towers of complexity {lit}`D` over the first {lit}`n` entries are
finitely many, at most {lit}`2^D · C(n + D, D)²`. -/
theorem card_towers_le (n D : ℕ) :
    Finite (Tower 0 0 n D) ∧
    Nat.card (Tower 0 0 n D) ≤ 2 ^ D * ((n + D).choose D) ^ 2 := by
  -- Split by height k ∈ Fin (D + 1).
  let e : Tower 0 0 n D ≃ Σ k : Fin (D + 1), {T : Tower 0 0 n D // T.k = k.val} :=
    { toFun := fun T => ⟨⟨T.k, by have := Tower.k_le T; omega⟩, ⟨T, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨kv, hkv⟩, ⟨T, hk⟩⟩ => by
        dsimp only at hk ⊢
        subst hk
        rfl }
  have : ∀ k : Fin (D + 1), Finite {T : Tower 0 0 n D // T.k = k.val} :=
    fun k => (card_towers_height_le n D k.val).1
  have hfin : Finite (Tower 0 0 n D) := Finite.of_equiv _ e.symm
  refine ⟨hfin, ?_⟩
  rw [Nat.card_congr e]
  have : ∀ k : Fin (D + 1), Fintype {T : Tower 0 0 n D // T.k = k.val} :=
    fun _ => Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hbound : ∀ k : Fin (D + 1),
      Fintype.card {T : Tower 0 0 n D // T.k = k.val} ≤
        (D - 1).choose k.val * ((n + D).choose D) ^ 2 := by
    intro k
    rw [← Nat.card_eq_fintype_card]
    have h44 := (card_towers_height_le n D k.val).2
    by_cases hk0 : k.val = 0
    · -- no tower has height 0
      have hemp : IsEmpty {T : Tower 0 0 n D // T.k = k.val} :=
        ⟨fun ⟨T, hT⟩ => by have := T.hk; omega⟩
      rw [Nat.card_eq_zero.2 (Or.inl hemp)]
      exact Nat.zero_le _
    · have hkD : k.val ≤ D := Nat.lt_succ_iff.1 k.isLt
      have hc1 : (n - 1).choose (k.val - 1) ≤ (n + D).choose D := by
        have h1 : (n - 1).choose (k.val - 1) ≤ (n + (k.val - 1)).choose (k.val - 1) :=
          Nat.choose_le_choose _ (by omega)
        have h2 : ∀ a b c : ℕ, b ≤ c → (a + b).choose b ≤ (a + c).choose c := by
          intro a b c hbc
          induction hbc with
          | refl => exact le_refl _
          | @step m hbm ih =>
            calc (a + b).choose b ≤ (a + m).choose m := ih
              _ ≤ (a + m + 1).choose (m + 1) := by
                rw [Nat.choose_succ_succ]
                omega
        exact le_trans h1 (h2 n (k.val - 1) D (by omega))
      have hc2 : (n + k.val - 1).choose (k.val - 1) ≤ (n + D).choose D := by
        have h1 : (n + k.val - 1).choose (k.val - 1) ≤ (n + (k.val - 1)).choose (k.val - 1) := by
          rw [show n + k.val - 1 = n + (k.val - 1) by omega]
        have h2 : ∀ a b c : ℕ, b ≤ c → (a + b).choose b ≤ (a + c).choose c := by
          intro a b c hbc
          induction hbc with
          | refl => exact le_refl _
          | @step m hbm ih =>
            calc (a + b).choose b ≤ (a + m).choose m := ih
              _ ≤ (a + m + 1).choose (m + 1) := by
                rw [Nat.choose_succ_succ]
                omega
        exact le_trans h1 (h2 n (k.val - 1) D (by omega))
      have hsq : (n - 1).choose (k.val - 1) * (n + k.val - 1).choose (k.val - 1) ≤
          ((n + D).choose D) ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul hc1 hc2
      calc Nat.card {T : Tower 0 0 n D // T.k = k.val}
          ≤ (D - 1).choose k.val * (n - 1).choose (k.val - 1) * (n + k.val - 1).choose (k.val - 1) := h44
        _ = (D - 1).choose k.val * ((n - 1).choose (k.val - 1) * (n + k.val - 1).choose (k.val - 1)) := by ring
        _ ≤ (D - 1).choose k.val * ((n + D).choose D) ^ 2 := Nat.mul_le_mul_left _ hsq
  calc ∑ k : Fin (D + 1), Fintype.card {T : Tower 0 0 n D // T.k = k.val}
      ≤ ∑ k : Fin (D + 1), (D - 1).choose k.val * ((n + D).choose D) ^ 2 :=
        Finset.sum_le_sum (fun k _ => hbound k)
    _ = (∑ k ∈ range (D + 1), (D - 1).choose k) * ((n + D).choose D) ^ 2 := by
        rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
    _ ≤ 2 ^ D * ((n + D).choose D) ^ 2 := by
        apply Nat.mul_le_mul_right
        have hsub : range D ⊆ range (D + 1) := range_mono (Nat.le_succ D)
        have hsum : ∑ k ∈ range (D + 1), (D - 1).choose k = 2 ^ (D - 1) := by
          rcases Nat.eq_zero_or_pos D with rfl | hD
          · simp
          · rw [show D + 1 = (D - 1 + 1) + 1 by omega, sum_range_succ,
              Nat.choose_eq_zero_of_lt (by omega), add_zero, Nat.sum_range_choose]
        rw [hsum]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le D 1)

/-! ## The count as a real bound

The combinatorial count is a product of binomial coefficients; the probability layer needs it
as an explicit growth rate in {lit}`n` and {lit}`D`. Relaxing
{lit}`C(n + D, D) ≤ (e · (n + D) / D)^D` turns {lit}`2^D · C(n + D, D)²` into the
{lit}`2^D · (e · n / D + e)^(2 * D)` of Chase, Hunter and Tao's Proposition 4.1. The binomial
form above is the sharper of the two; this one is for feeding into estimates. -/

open Nat in
/-- {lit}`C(n + D, D) ≤ (e · (n + D) / D)^D`, from {lit}`Nat.choose_le_pow_div` and
{lit}`D^D / D! ≤ e^D`. -/
theorem choose_le_exp_pow (n D : ℕ) (hD : 1 ≤ D) :
    ((n + D).choose D : ℝ) ≤ (Real.exp 1 * ((n : ℝ) + D) / D) ^ D := by
  have hDpos : (0:ℝ) < (D:ℝ) := by exact_mod_cast hD
  have hfac : (0:ℝ) < (D ! : ℝ) := by exact_mod_cast D.factorial_pos
  have h1 : ((n + D).choose D : ℝ) ≤ (((n : ℝ) + D) ^ D) / D ! := by
    have := Nat.choose_le_pow_div (α := ℝ) D (n + D)
    push_cast at this ⊢
    exact this
  have h3 : (D:ℝ) ^ D ≤ Real.exp D * (D ! : ℝ) := by
    have h2 := Real.pow_div_factorial_le_exp D hDpos.le D
    rw [div_le_iff₀ hfac] at h2; linarith
  have hrhs : (Real.exp 1 * ((n : ℝ) + D) / D) ^ D
      = Real.exp D * ((n:ℝ) + D) ^ D / (D:ℝ) ^ D := by
    rw [div_pow, mul_pow, ← Real.exp_natCast_mul, mul_one]
  rw [hrhs]
  refine h1.trans ?_
  rw [div_le_div_iff₀ hfac (by positivity)]
  have hbase : (0:ℝ) ≤ ((n : ℝ) + D) ^ D := by positivity
  calc ((n : ℝ) + D) ^ D * (D:ℝ) ^ D
      ≤ ((n : ℝ) + D) ^ D * (Real.exp D * (D ! : ℝ)) := by nlinarith [hbase, h3]
    _ = Real.exp ↑D * ((n:ℝ) + D) ^ D * (D ! : ℝ) := by ring

/-- Lemma 4.4 as the real bound CHT's Proposition 4.1 uses: the towers of complexity {lit}`D`
over the first {lit}`n` entries number at most {lit}`2^D · (e · n / D + e)^(2 * D)`. This is the
relaxation of {lit}`card_towers_le`, which is sharper. -/
theorem card_towers_le_real (n D : ℕ) (hD : 1 ≤ D) :
    (Nat.card (Tower 0 0 n D) : ℝ) ≤ 2 ^ D * (Real.exp 1 * n / D + Real.exp 1) ^ (2 * D) := by
  have hDpos : (0:ℝ) < (D:ℝ) := by exact_mod_cast hD
  -- `e * n / D + e = e * (n + D) / D`
  have hsplit : Real.exp 1 * (n : ℝ) / D + Real.exp 1 = Real.exp 1 * ((n : ℝ) + D) / D := by
    field_simp
  have hch := choose_le_exp_pow n D hD
  have hch0 : (0:ℝ) ≤ ((n + D).choose D : ℝ) := by positivity
  have hcard : (Nat.card (Tower 0 0 n D) : ℝ) ≤ 2 ^ D * ((n + D).choose D : ℝ) ^ 2 := by
    have h := (card_towers_le n D).2
    calc (Nat.card (Tower 0 0 n D) : ℝ) ≤ ((2 ^ D * ((n + D).choose D) ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast h
      _ = 2 ^ D * ((n + D).choose D : ℝ) ^ 2 := by push_cast; ring
  refine hcard.trans ?_
  rw [hsplit, two_mul, pow_add, ← sq]
  gcongr

end Tessella.Proofs.GilbreathTowers
