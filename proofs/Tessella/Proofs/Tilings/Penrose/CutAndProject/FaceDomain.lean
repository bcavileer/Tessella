module

public import Tessella.Proofs.Tilings.Penrose.CutAndProject.Tie

/-! Complementary coordinates for five-dimensional Penrose faces. -/

public section

namespace Tessella.Exact.PenroseWindow

open scoped BigOperators

@[expose] def complementaryCoordinates (k l : Fin 5) (t : Fin 5 → ℝ) : Prop :=
  ∀ j, if j = k ∨ j = l then t j = 0 else 0 < t j ∧ t j < 1

@[expose] noncomputable def pageEmbed (w : ℝ × ℝ) (j : Fin 5) : ℝ :=
  w.1 * (pageDirection j).1 + w.2 * (pageDirection j).2

@[expose] def strictWindow (n : Fin 5 → ℝ) : Prop :=
  ∀ a b : Fin 5, a < b →
    (facetLower a b).toReal < facetDotReal a b n ∧
      facetDotReal a b n < (facetUpper a b).toReal

theorem facetLower_toReal (a b : Fin 5) :
    (facetLower a b).toReal = ∑ j, min 0 (facetCoefficient a b j).toReal := by
  have hf (js : List (Fin 5)) (s : Q5) :
      (js.foldl (fun s j => if (facetCoefficient a b j).isNonneg then s
        else QuadraticInt.add s (facetCoefficient a b j)) s).toReal =
      s.toReal + (js.map fun j => min 0 (facetCoefficient a b j).toReal).sum := by
    induction js generalizing s with
    | nil => simp
    | cons j js ih =>
      by_cases hc : 0 ≤ (facetCoefficient a b j).toReal
      · have hb := (isNonneg_iff _).mpr hc
        simp [hb, ih, min_def, hc]
      · have hb : (facetCoefficient a b j).isNonneg = false := by
          cases h : (facetCoefficient a b j).isNonneg
          · rfl
          · exact False.elim (hc ((isNonneg_iff _).mp h))
        simp [hb, ih, QuadraticInt.toReal_add, min_def, hc, add_assoc]
  rw [facetLower, hf]
  simp [List.finRange, Fin.sum_univ_succ, QuadraticInt.toReal_zero]

theorem facetUpper_toReal (a b : Fin 5) :
    (facetUpper a b).toReal = ∑ j, max 0 (facetCoefficient a b j).toReal := by
  have hf (js : List (Fin 5)) (s : Q5) :
      (js.foldl (fun s j => if (facetCoefficient a b j).isNonneg then
        QuadraticInt.add s (facetCoefficient a b j) else s) s).toReal =
      s.toReal + (js.map fun j => max 0 (facetCoefficient a b j).toReal).sum := by
    induction js generalizing s with
    | nil => simp
    | cons j js ih =>
      by_cases hc : 0 ≤ (facetCoefficient a b j).toReal
      · have hb := (isNonneg_iff _).mpr hc
        simp [hb, ih, QuadraticInt.toReal_add, max_def, hc, add_assoc]
      · have hb : (facetCoefficient a b j).isNonneg = false := by
          cases h : (facetCoefficient a b j).isNonneg
          · rfl
          · exact False.elim (hc ((isNonneg_iff _).mp h))
        simp [hb, ih, max_def, hc]
  rw [facetUpper, hf]
  simp [List.finRange, Fin.sum_univ_succ, QuadraticInt.toReal_zero]

theorem facetDotReal_pageEmbed (a b : Fin 5) (w : ℝ × ℝ) :
    facetDotReal a b (pageEmbed w) = 0 := by
  unfold pageEmbed
  rw [facetDotReal_add, facetDotReal_smul, facetDotReal_smul,
    (facetDotReal_page a b).1, (facetDotReal_page a b).2]
  ring

theorem hiddenPoint_pageEmbed (w : ℝ × ℝ) :
    hiddenPoint (pageEmbed w) = (0, 0, 0) := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  apply Prod.ext
  · norm_num [hiddenPoint, pageEmbed, hiddenDirection, hiddenIndex,
      Fin.sum_univ_succ, pageDirection, directionX, directionY]
    ring_nf
    simp only [hs]
    ring
  · apply Prod.ext
    all_goals
      norm_num [hiddenPoint, pageEmbed, hiddenDirection, hiddenIndex,
        Fin.sum_univ_succ, pageDirection, directionX, directionY]
    all_goals ring_nf

theorem facetDotReal_eq_of_hiddenPoint_eq (n t : Fin 5 → ℝ)
    (h : hiddenPoint n = hiddenPoint t) (a b : Fin 5) :
    facetDotReal a b n = facetDotReal a b t := by
  have hn : n = fun j =>
      (2 / 5) * pageEmbed (pagePoint n) j +
      (2 / 5) * ((hiddenPoint n).1 * (hiddenDirection j).1 +
        (hiddenPoint n).2.1 * (hiddenDirection j).2.1) +
      (hiddenPoint n).2.2 / 5 := by
    funext j
    exact projection_reconstruction n j
  have ht : t = fun j =>
      (2 / 5) * pageEmbed (pagePoint t) j +
      (2 / 5) * ((hiddenPoint t).1 * (hiddenDirection j).1 +
        (hiddenPoint t).2.1 * (hiddenDirection j).2.1) +
      (hiddenPoint t).2.2 / 5 := by
    funext j
    exact projection_reconstruction t j
  rw [hn, ht]
  simp only [facetDotReal_add, facetDotReal_smul, facetDotReal_pageEmbed, h]

theorem pageDirection_det_ne_zero (k l : Fin 5) (hkl : k ≠ l) :
    (pageDirection k).1 * (pageDirection l).2 -
      (pageDirection l).1 * (pageDirection k).2 ≠ 0 := by
  have hp := sine72_pos
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hg : 0 < Real.sqrt 5 - 1 := by
    nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  have hm := mul_pos hp hg
  fin_cases k <;> fin_cases l
  all_goals norm_num at hkl
  all_goals norm_num [pageDirection, directionX, directionY]
  all_goals repeat' constructor
  all_goals intro h; nlinarith

/-- Each hidden fiber has a unique representative with the two face coordinates zero. -/
theorem hiddenPoint_complementary_representative (n : Fin 5 → ℝ)
    (k l : Fin 5) (hkl : k ≠ l) :
    ∃ t : Fin 5 → ℝ, t k = 0 ∧ t l = 0 ∧ hiddenPoint n = hiddenPoint t := by
  let d := (pageDirection k).1 * (pageDirection l).2 -
    (pageDirection l).1 * (pageDirection k).2
  have hd : d ≠ 0 := pageDirection_det_ne_zero k l hkl
  let w : ℝ × ℝ :=
    ((n k * (pageDirection l).2 - n l * (pageDirection k).2) / d,
      ((pageDirection k).1 * n l - (pageDirection l).1 * n k) / d)
  let t : Fin 5 → ℝ := fun j => n j - pageEmbed w j
  have hk : t k = 0 := by
    dsimp [t, pageEmbed, w]
    field_simp
    dsimp [d]
    ring
  have hl : t l = 0 := by
    dsimp [t, pageEmbed, w]
    field_simp
    dsimp [d]
    ring
  refine ⟨t, hk, hl, ?_⟩
  have hw := hiddenPoint_pageEmbed w
  apply Prod.ext
  · have hx := congrArg Prod.fst hw
    change (∑ j, pageEmbed w j * (hiddenDirection j).1) = 0 at hx
    simp only [hiddenPoint, t, sub_mul, Finset.sum_sub_distrib]
    rw [hx, sub_zero]
  · apply Prod.ext
    · have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hw
      change (∑ j, pageEmbed w j * (hiddenDirection j).2.1) = 0 at hy
      simp only [hiddenPoint, t, sub_mul, Finset.sum_sub_distrib]
      rw [hy, sub_zero]
    · have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hw
      change (∑ j, pageEmbed w j) = 0 at hz
      simp only [hiddenPoint, t, Finset.sum_sub_distrib]
      rw [hz, sub_zero]

@[expose] def corner (n : Fin 5 → ℝ) (k l : Fin 5) (s u : Bool) (j : Fin 5) : ℝ :=
  n j + (if j = k then if s then 1 else 0 else 0) +
    (if j = l then if u then 1 else 0 else 0)

@[expose] def fourWindow (n : Fin 5 → ℝ) (k l : Fin 5) : Prop :=
  ∀ s u : Bool, strictWindow (corner n k l s u)

theorem facetDotReal_corner (n : Fin 5 → ℝ) (k l a b : Fin 5) (s u : Bool) :
    facetDotReal a b (corner n k l s u) =
      facetDotReal a b n + (if s then 1 else 0) * (facetCoefficient a b k).toReal +
        (if u then 1 else 0) * (facetCoefficient a b l).toReal := by
  simp [facetDotReal, corner, mul_add, Finset.sum_add_distrib, mul_ite]

theorem fourWindow_congr_hidden (n t : Fin 5 → ℝ) (k l : Fin 5)
    (h : hiddenPoint n = hiddenPoint t) : fourWindow n k l ↔ fourWindow t k l := by
  unfold fourWindow strictWindow
  simp only [facetDotReal_corner, facetDotReal_eq_of_hiddenPoint_eq n t h]

theorem facetCoefficient_off_active (a b j : Fin 5)
    (hab : a ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    (facetCoefficient a b j).toReal ≠ 0 := by
  have hc : ∀ a b j : Fin 5, a ≠ b → j ≠ a → j ≠ b →
      (facetCoefficient a b j).a ≠ 0 ∨ (facetCoefficient a b j).b ≠ 0 := by decide
  intro hz
  have hz' := (sqrt5_eq_zero_iff (facetCoefficient a b j).a
    (facetCoefficient a b j).b).mp hz
  rcases hc a b j hab hja hjb with ha | hb
  · exact ha hz'.1
  · exact hb hz'.2

theorem complementary_pair (k l j : Fin 5)
    (hkl : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ∃ a b : Fin 5, a < b ∧ j ≠ a ∧ j ≠ b ∧
      ∀ i, i ≠ k → i ≠ l → i ≠ j → i = a ∨ i = b := by
  have h : ∀ k l j : Fin 5, k ≠ l → j ≠ k → j ≠ l →
      ∃ a b : Fin 5, a < b ∧ j ≠ a ∧ j ≠ b ∧
        ∀ i, i ≠ k → i ≠ l → i ≠ j → i = a ∨ i = b := by decide
  exact h k l j hkl hjk hjl

private theorem sum_three (f : Fin 5 → ℝ) (k l j : Fin 5)
    (hkl : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hzero : ∀ i, i ≠ k → i ≠ l → i ≠ j → f i = 0) :
    (∑ i, f i) = f k + f l + f j := by
  have h := Finset.sum_subset (show ({k, l, j} : Finset (Fin 5)) ⊆
      Finset.univ by simp) (fun i _ hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hzero i hi.1 hi.2.1 hi.2.2)
  rw [← h]
  simp [hkl, Ne.symm hjk, Ne.symm hjl, add_assoc]

theorem min_mul_max (c x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    min 0 c ≤ c * x ∧ c * x ≤ max 0 c := by
  by_cases hc : 0 ≤ c
  · simp only [min_eq_left hc, max_eq_right hc]
    constructor <;> nlinarith
  · have hc' : c ≤ 0 := le_of_lt (not_le.mp hc)
    simp only [min_eq_right hc', max_eq_left hc']
    constructor <;> nlinarith

theorem min_mul_max_strict (c x : ℝ) (hc : c ≠ 0)
    (hx : 0 < x ∧ x < 1) :
    min 0 c < c * x ∧ c * x < max 0 c := by
  rcases lt_or_gt_of_ne hc with hc | hc
  · simp only [min_eq_right hc.le, max_eq_left hc.le]
    constructor <;> nlinarith
  · simp only [min_eq_left hc.le, max_eq_right hc.le]
    constructor <;> nlinarith

/-- The four corner tests force every complementary coordinate into {lean}`(0,1)`. -/
theorem fourWindow_complementary_coordinates (t : Fin 5 → ℝ) (k l : Fin 5)
    (hkl : k ≠ l) (hk : t k = 0) (hl : t l = 0) (hw : fourWindow t k l) :
    complementaryCoordinates k l t := by
  intro j
  split
  · rename_i hj
    rcases hj with rfl | rfl
    · exact hk
    · exact hl
  · rename_i hj
    simp only [not_or] at hj
    obtain ⟨a, b, hab, hja, hjb, habcover⟩ :=
      complementary_pair k l j hkl hj.1 hj.2
    let c : Fin 5 → ℝ := fun i => (facetCoefficient a b i).toReal
    have hzero (i : Fin 5) (hik : i ≠ k) (hil : i ≠ l) (hij : i ≠ j) :
        c i = 0 := by
      rcases habcover i hik hil hij with hi | hi
      · simp [c, hi, (facetCoefficient_active a b).1]
      · simp [c, hi, (facetCoefficient_active a b).2]
    have hmin := sum_three (fun i => min 0 (c i)) k l j hkl hj.1 hj.2
      (fun i hik hil hij => by rw [hzero i hik hil hij]; simp)
    have hmax := sum_three (fun i => max 0 (c i)) k l j hkl hj.1 hj.2
      (fun i hik hil hij => by rw [hzero i hik hil hij]; simp)
    have hdot : facetDotReal a b t = c j * t j := by
      apply Finset.sum_eq_single j
      · intro i _ hij
        by_cases hik : i = k
        · simp [hik, hk]
        by_cases hil : i = l
        · simp [hil, hl]
        · change c i * t i = 0
          rw [hzero i hik hil hij, zero_mul]
      · simp
    have hlo := (hw (decide (c k < 0)) (decide (c l < 0)) a b hab).1
    have hhi := (hw (decide (0 ≤ c k)) (decide (0 ≤ c l)) a b hab).2
    rw [facetDotReal_corner, hdot, facetLower_toReal] at hlo
    rw [facetDotReal_corner, hdot, facetUpper_toReal] at hhi
    change (∑ i, min 0 (c i)) <
      c j * t j + (if decide (c k < 0) then 1 else 0) * c k +
        (if decide (c l < 0) then 1 else 0) * c l at hlo
    change c j * t j + (if decide (0 ≤ c k) then 1 else 0) * c k +
        (if decide (0 ≤ c l) then 1 else 0) * c l <
      ∑ i, max 0 (c i) at hhi
    rw [hmin] at hlo
    rw [hmax] at hhi
    have hminterm (x : ℝ) :
        (if decide (x < 0) then 1 else 0) * x = min 0 x := by
      by_cases hx : 0 ≤ x
      · simp [hx, not_lt.mpr hx]
      · simp [hx, min_def, not_le.mp hx]
    have hmaxterm (x : ℝ) :
        (if decide (0 ≤ x) then 1 else 0) * x = max 0 x := by
      by_cases hx : 0 ≤ x <;> simp [hx, max_def]
    rw [hminterm, hminterm] at hlo
    rw [hmaxterm, hmaxterm] at hhi
    have hc : c j ≠ 0 :=
      facetCoefficient_off_active a b j (ne_of_lt hab) hja hjb
    rcases lt_or_gt_of_ne hc with hc | hc
    · simp only [min_eq_right hc.le, max_eq_left hc.le] at hlo hhi
      constructor <;> nlinarith
    · simp only [min_eq_left hc.le, max_eq_right hc.le] at hlo hhi
      constructor <;> nlinarith

theorem complementary_coordinates_fourWindow (t : Fin 5 → ℝ) (k l : Fin 5)
    (hkl : k ≠ l) (ht : complementaryCoordinates k l t) : fourWindow t k l := by
  intro s u a b hab
  let x := corner t k l s u
  have hx (j : Fin 5) : 0 ≤ x j ∧ x j ≤ 1 := by
    have h := ht j
    by_cases hjk : j = k
    · simp [hjk] at h
      cases s <;> cases u <;> simp [x, corner, hjk, h, hkl]
    by_cases hjl : j = l
    · simp [hjl] at h
      cases s <;> cases u <;> simp [x, corner, hjl, h, Ne.symm hkl]
    · simp [hjk, hjl] at h
      simp [x, corner, hjk, hjl]
      exact ⟨h.1.le, h.2.le⟩
  have hj : ∃ j : Fin 5, j ≠ k ∧ j ≠ l ∧ j ≠ a ∧ j ≠ b := by
    have h : ∀ k l a b : Fin 5,
        ∃ j : Fin 5, j ≠ k ∧ j ≠ l ∧ j ≠ a ∧ j ≠ b := by decide
    exact h k l a b
  obtain ⟨j, hjk, hjl, hja, hjb⟩ := hj
  have hjx : 0 < x j ∧ x j < 1 := by
    have h := ht j
    simpa [x, corner, hjk, hjl] using h
  have hjc := facetCoefficient_off_active a b j (ne_of_lt hab) hja hjb
  rw [facetLower_toReal, facetUpper_toReal]
  constructor
  · apply Finset.sum_lt_sum
    · intro i _
      exact (min_mul_max _ _ (hx i)).1
    · exact ⟨j, Finset.mem_univ _, (min_mul_max_strict _ _ hjc hjx).1⟩
  · apply Finset.sum_lt_sum
    · intro i _
      exact (min_mul_max _ _ (hx i)).2
    · exact ⟨j, Finset.mem_univ _, (min_mul_max_strict _ _ hjc hjx).2⟩

/-- Four strict vertex tests are precisely the open complementary parallelepiped. -/
theorem fourWindow_iff_complementary_coordinates (n : Fin 5 → ℝ) (k l : Fin 5)
    (hkl : k ≠ l) :
    fourWindow n k l ↔
      ∃ t : Fin 5 → ℝ, complementaryCoordinates k l t ∧
        hiddenPoint n = hiddenPoint t := by
  constructor
  · intro hw
    obtain ⟨t, hk, hl, hh⟩ := hiddenPoint_complementary_representative n k l hkl
    exact ⟨t, fourWindow_complementary_coordinates t k l hkl hk hl
      ((fourWindow_congr_hidden n t k l hh).mp hw), hh⟩
  · rintro ⟨t, ht, hh⟩
    exact (fourWindow_congr_hidden n t k l hh).mpr
      (complementary_coordinates_fourWindow t k l hkl ht)

@[expose] noncomputable def pushedCoordinates (n shift : Grid5) (ε : ℝ)
    (j : Fin 5) : ℝ :=
  ((shifted n shift j : ℝ) + ε * (tieDirection j : ℝ)) / 10000

theorem mem_facePairs_iff (a b : Fin 5) : (a, b) ∈ facePairs ↔ a < b := by
  fin_cases a <;> fin_cases b <;> norm_num [facePairs]

theorem facetDotReal_pushed (n shift : Grid5) (ε : ℝ) (a b : Fin 5) :
    facetDotReal a b (pushedCoordinates n shift ε) =
      ((facetDot a b (shifted n shift)).toReal +
        ε * (facetDot a b tieDirection).toReal) / 10000 := by
  have h : pushedCoordinates n shift ε = fun j =>
      (1 / 10000) * ((shifted n shift j : ℝ) + ε * (tieDirection j : ℝ)) := by
    funext j
    simp [pushedCoordinates, div_eq_mul_inv, mul_comm]
  rw [h, facetDotReal_smul, facetDotReal_add, facetDotReal_smul,
    ← facetDot_toReal, ← facetDot_toReal]
  ring

theorem pushedWindow (n shift : Grid5) (ε : ℝ) :
    (∀ v ∈ realMargins n shift ε, 0 < v) ↔
      strictWindow (pushedCoordinates n shift ε) := by
  rw [realMargins_iff_bounds]
  constructor
  · intro h a b hab
    have hb := h (a, b) ((mem_facePairs_iff a b).mpr hab)
    rw [facetDotReal_pushed]
    constructor <;> linarith
  · intro h p hp
    have hb := h p.1 p.2 ((mem_facePairs_iff p.1 p.2).mp hp)
    rw [facetDotReal_pushed] at hb
    constructor <;> linarith

theorem pushedCoordinates_step (n shift : Grid5) (k : Fin 5) (ε : ℝ) :
    pushedCoordinates (gridAdd n (gridStep k)) shift ε =
      fun j => pushedCoordinates n shift ε j + if j = k then 1 else 0 := by
  funext j
  simp only [pushedCoordinates, shifted_get, gridAdd_get, gridStep_get]
  split_ifs <;> push_cast <;> ring

theorem pushedFace (n shift : Grid5) (k l : Fin 5) (ε : ℝ)
    (h0 : strictWindow (pushedCoordinates n shift ε))
    (h1 : strictWindow (pushedCoordinates (gridAdd n (gridStep k)) shift ε))
    (h2 : strictWindow (pushedCoordinates (gridAdd n (gridStep l)) shift ε))
    (h3 : strictWindow
      (pushedCoordinates (gridAdd (gridAdd n (gridStep k)) (gridStep l)) shift ε)) :
    fourWindow (pushedCoordinates n shift ε) k l := by
  intro s u
  change strictWindow (fun j => corner (pushedCoordinates n shift ε) k l s u j)
  cases s <;> cases u
  · simpa [corner] using h0
  · simpa [corner, pushedCoordinates_step] using h2
  · simpa [corner, pushedCoordinates_step] using h1
  · simpa [corner, pushedCoordinates_step] using h3

theorem pushedFace_iff (n shift : Grid5) (k l : Fin 5) (ε : ℝ) :
    fourWindow (pushedCoordinates n shift ε) k l ↔
      strictWindow (pushedCoordinates n shift ε) ∧
      strictWindow (pushedCoordinates (gridAdd n (gridStep k)) shift ε) ∧
      strictWindow (pushedCoordinates (gridAdd n (gridStep l)) shift ε) ∧
      strictWindow
        (pushedCoordinates (gridAdd (gridAdd n (gridStep k)) (gridStep l)) shift ε) := by
  constructor
  · intro hw
    have h0 := hw false false
    have h1 := hw true false
    have h2 := hw false true
    have h3 := hw true true
    change strictWindow (fun j => corner (pushedCoordinates n shift ε) k l false false j)
      at h0
    change strictWindow (fun j => corner (pushedCoordinates n shift ε) k l true false j)
      at h1
    change strictWindow (fun j => corner (pushedCoordinates n shift ε) k l false true j)
      at h2
    change strictWindow (fun j => corner (pushedCoordinates n shift ε) k l true true j)
      at h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [corner] using h0
    · simpa [corner, pushedCoordinates_step] using h1
    · simpa [corner, pushedCoordinates_step] using h2
    · simpa [corner, pushedCoordinates_step] using h3
  · rintro ⟨h0, h1, h2, h3⟩
    exact pushedFace n shift k l ε h0 h1 h2 h3

end Tessella.Exact.PenroseWindow
