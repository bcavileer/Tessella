module

public import Tessella.Proofs.Tilings.Penrose.CutAndProject.Potential
public import Tessella.Proofs.Tilings.Penrose.CutAndProject.Disjoint
public import Tessella.Proofs.Tilings.AmmannBeenker.Cover
public import Tessella.Proofs.Tilings.Penrose.CutAndProject.Push

/-! Multigrid minimizers for five-dimensional Penrose cut-and-project. -/

public section

namespace Tessella.Exact.PenroseWindow

open AmmannBeenkerWindow (gridSlope gridPotential_step gridNextTime
  gridPotential_affine_to_next gridSlope_eq_affine firstGridLine)
open scoped BigOperators

theorem gridDot_step (j : Fin 5) (w d : ℝ × ℝ) (τ : ℝ) :
    gridDot j (w.1 + τ * d.1, w.2 + τ * d.2) =
      gridDot j w + τ * gridDot j d := by
  simp only [gridDot, pageEmbed]
  ring

theorem multigridPotential_min_directional (γ : Fin 5 → ℝ) (z w d : ℝ × ℝ)
    (hmin : ∀ v, multigridPotential γ z w ≤ multigridPotential γ z v) :
    d.1 * z.1 + d.2 * z.2 ≤
      ∑ j, gridSlope (gridDot j w - γ j) (gridDot j d) := by
  classical
  choose δ hδ hstep using
    (fun j : Fin 5 => gridPotential_step (gridDot j w - γ j) (gridDot j d))
  let bounds := Finset.univ.image δ
  have hbounds : bounds.Nonempty := ⟨δ 0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
  let D := bounds.min' hbounds
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem bounds hbounds)
  have hD : 0 < D := by
    dsimp [D]
    rw [← hj]
    exact hδ j
  have hDj (j : Fin 5) : D ≤ δ j :=
    Finset.min'_le bounds _ (Finset.mem_image.mpr ⟨j, by simp, rfl⟩)
  let τ := D / 2
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have ht : τ < D := by dsimp [τ]; linarith
  have hs (j : Fin 5) := hstep j τ hτ (lt_of_lt_of_le ht (hDj j))
  have hm := hmin (w.1 + τ * d.1, w.2 + τ * d.2)
  have hdot (j : Fin 5) :
      gridDot j (w.1 + τ * d.1, w.2 + τ * d.2) - γ j =
        (gridDot j w - γ j) + τ * gridDot j d := by
    rw [gridDot_step]
    ring
  simp only [multigridPotential, hdot, hs, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hm
  nlinarith

theorem multigridPotential_min_stationary_direction
    (γ : Fin 5 → ℝ) (z w d : ℝ × ℝ)
    (hmin : ∀ v, multigridPotential γ z w ≤ multigridPotential γ z v)
    (hn : ∀ j, gridDot j d ≠ 0 →
      gridDot j w - γ j ≠ (Int.floor (gridDot j w - γ j) : ℝ)) :
    (∑ j, ((Int.floor (gridDot j w - γ j) : ℝ) + 1) * gridDot j d) =
      d.1 * z.1 + d.2 * z.2 := by
  have hp := multigridPotential_min_directional γ z w d hmin
  let nd : ℝ × ℝ := (-d.1, -d.2)
  have hm := multigridPotential_min_directional γ z w nd hmin
  have hnd (j : Fin 5) : gridDot j nd = -gridDot j d := by
    simp [nd, gridDot, pageEmbed]
    ring
  have hs (j : Fin 5) :
      gridSlope (gridDot j w - γ j) (gridDot j d) =
        ((Int.floor (gridDot j w - γ j) : ℝ) + 1) * gridDot j d :=
    gridSlope_eq_affine _ _ (hn j)
  have hs' (j : Fin 5) :
      gridSlope (gridDot j w - γ j) (gridDot j nd) =
        -(((Int.floor (gridDot j w - γ j) : ℝ) + 1) * gridDot j d) := by
    rw [gridSlope_eq_affine]
    · rw [hnd]; ring
    · rw [hnd]
      intro hj
      exact hn j (by simpa using hj)
  simp only [hs] at hp
  simp only [hs', Finset.sum_neg_distrib, nd] at hm
  linarith

theorem multigridPotential_min_first_line
    (γ : Fin 5 → ℝ) (z w d : ℝ × ℝ)
    (hmin : ∀ v, multigridPotential γ z w ≤ multigridPotential γ z v)
    (hmove : ∃ j, gridDot j d ≠ 0)
    (hn : ∀ j, gridDot j d ≠ 0 →
      gridDot j w - γ j ≠ (Int.floor (gridDot j w - γ j) : ℝ)) :
    ∃ t > 0,
      (∀ v, multigridPotential γ z (w.1 + t * d.1, w.2 + t * d.2) ≤
        multigridPotential γ z v) ∧
      ∃ j, gridDot j d ≠ 0 ∧
        ∃ n : ℤ, gridDot j (w.1 + t * d.1, w.2 + t * d.2) - γ j = n := by
  let s := fun j => gridDot j w - γ j
  let h := fun j => gridDot j d
  obtain ⟨t, ht, hhit, hbound⟩ := firstGridLine s h hmove hn
  have hstationary := multigridPotential_min_stationary_direction γ z w d hmin hn
  have hdot (j : Fin 5) :
      gridDot j (w.1 + t * d.1, w.2 + t * d.2) - γ j =
        s j + t * h j := by
    rw [gridDot_step]
    dsimp [s, h]
    ring
  have hpiece (j : Fin 5) :
      Tessella.Proofs.CutAndProject.gridPotential (s j + t * h j) =
        Tessella.Proofs.CutAndProject.gridPotential (s j) +
          t * (((Int.floor (s j) : ℝ) + 1) * h j) := by
    by_cases hj : h j = 0
    · simp [hj]
    · exact gridPotential_affine_to_next _ _ _ hj ht.le (hbound j hj)
  have heq : multigridPotential γ z (w.1 + t * d.1, w.2 + t * d.2) =
      multigridPotential γ z w := by
    simp only [multigridPotential, hdot, hpiece, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    change (∑ j, ((Int.floor (s j) : ℝ) + 1) * h j) =
      d.1 * z.1 + d.2 * z.2 at hstationary
    rw [hstationary]
    ring
  refine ⟨t, ht, ?_, ?_⟩
  · intro v
    rw [heq]
    exact hmin v
  · obtain ⟨j, hj, n, hnj⟩ := hhit
    refine ⟨j, hj, n, ?_⟩
    rw [hdot]
    exact hnj

@[expose] noncomputable def gridLineActive (γ : Fin 5 → ℝ) (w : ℝ × ℝ)
    (j : Fin 5) : Prop :=
  gridDot j w - γ j = (Int.floor (gridDot j w - γ j) : ℝ)

@[expose] noncomputable def gridLineTangent (j : Fin 5) : ℝ × ℝ :=
  (-(pageDirection j).2, (pageDirection j).1)

theorem gridLineTangent_dot_self (j : Fin 5) :
    gridDot j (gridLineTangent j) = 0 := by
  simp [gridDot, pageEmbed, gridLineTangent]
  ring

theorem gridLineTangent_dot_ne (j k : Fin 5) (h : k ≠ j) :
    gridDot k (gridLineTangent j) ≠ 0 := by
  have hd := pageDirection_det_ne_zero j k (Ne.symm h)
  simp only [gridDot, pageEmbed, gridLineTangent] at *
  intro hz
  apply hd
  linarith

theorem multigridPotential_min_two_lines (γ : Fin 5 → ℝ) (z : ℝ × ℝ) :
    ∃ w, (∀ v, multigridPotential γ z w ≤ multigridPotential γ z v) ∧
      ∃ j k, j ≠ k ∧ gridLineActive γ w j ∧ gridLineActive γ w k := by
  obtain ⟨w, hw⟩ := multigridPotential_exists_minimizer γ z
  have hline : ∃ w, (∀ v, multigridPotential γ z w ≤ multigridPotential γ z v) ∧
      ∃ j, gridLineActive γ w j := by
    by_cases h : ∃ j, gridLineActive γ w j
    · exact ⟨w, hw, h⟩
    · have hmove : ∃ j, gridDot j (1, 0) ≠ 0 := by
        refine ⟨0, ?_⟩
        norm_num [gridDot, pageEmbed, pageDirection, directionX, directionY]
      have hn : ∀ j, gridDot j (1, 0) ≠ 0 →
          gridDot j w - γ j ≠ (Int.floor (gridDot j w - γ j) : ℝ) :=
        fun j _ hj => h ⟨j, hj⟩
      obtain ⟨t, _, hmin, j, _, n, hj⟩ :=
        multigridPotential_min_first_line γ z w (1, 0) hw hmove hn
      refine ⟨(w.1 + t * 1, w.2 + t * 0), hmin, j, ?_⟩
      dsimp [gridLineActive]
      rw [hj]
      simp
  obtain ⟨w, hw, j, hj⟩ := hline
  by_cases htwo : ∃ k, k ≠ j ∧ gridLineActive γ w k
  · obtain ⟨k, hkj, hk⟩ := htwo
    exact ⟨w, hw, j, k, Ne.symm hkj, hj, hk⟩
  · have hmove : ∃ k, gridDot k (gridLineTangent j) ≠ 0 := by
      by_cases hj0 : j = 0
      · exact ⟨1, gridLineTangent_dot_ne _ _ (by rw [hj0]; decide)⟩
      · exact ⟨0, gridLineTangent_dot_ne _ _ (Ne.symm hj0)⟩
    have hn : ∀ k, gridDot k (gridLineTangent j) ≠ 0 →
        gridDot k w - γ k ≠ (Int.floor (gridDot k w - γ k) : ℝ) := by
      intro k hk hactive
      have hkj : k ≠ j := by
        intro he
        subst k
        exact hk (gridLineTangent_dot_self j)
      exact htwo ⟨k, hkj, hactive⟩
    obtain ⟨t, _, hmin, k, hk, n, hhit⟩ :=
      multigridPotential_min_first_line γ z w (gridLineTangent j) hw hmove hn
    let w' := (w.1 + t * (gridLineTangent j).1, w.2 + t * (gridLineTangent j).2)
    have hkj : k ≠ j := by
      intro he
      subst k
      exact hk (gridLineTangent_dot_self j)
    have hj' : gridLineActive γ w' j := by
      have hd : gridDot j w' = gridDot j w := by
        rw [gridDot_step, gridLineTangent_dot_self]
        simp
      simpa [gridLineActive, hd] using hj
    have hk' : gridLineActive γ w' k := by
      dsimp [gridLineActive, w']
      rw [hhit]
      simp
    exact ⟨w', hmin, j, k, Ne.symm hkj, hj', hk'⟩

@[expose] noncomputable def gridBaseCoordinates
    (γ : Fin 5 → ℝ) (w : ℝ × ℝ) (j : Fin 5) : ℤ := by
  classical
  exact if gridLineActive γ w j then Int.floor (gridDot j w - γ j)
    else Int.floor (gridDot j w - γ j) + 1

@[expose] def realShiftNonsingular (γ : Fin 5 → ℝ) : Prop :=
  ∀ w j k, j ≠ k → gridLineActive γ w j → gridLineActive γ w k →
    ∀ i, gridLineActive γ w i → i = j ∨ i = k

theorem multigridPotential_min_two_line_bound
    (γ : Fin 5 → ℝ) (z w d : ℝ × ℝ) (j k : Fin 5)
    (hmin : ∀ v, multigridPotential γ z w ≤ multigridPotential γ z v)
    (hjk : j ≠ k) (hj : gridLineActive γ w j) (hk : gridLineActive γ w k)
    (honly : ∀ i, gridLineActive γ w i → i = j ∨ i = k) :
    d.1 * z.1 + d.2 * z.2 ≤
      (∑ i, (gridBaseCoordinates γ w i : ℝ) * gridDot i d) +
        max 0 (gridDot j d) + max 0 (gridDot k d) := by
  classical
  have hs (i : Fin 5) :
      gridSlope (gridDot i w - γ i) (gridDot i d) =
        (gridBaseCoordinates γ w i : ℝ) * gridDot i d +
          if i = j ∨ i = k then max 0 (gridDot i d) else 0 := by
    by_cases hi : gridLineActive γ w i
    · have h := honly i hi
      have he : gridDot i w - γ i = (Int.floor (gridDot i w - γ i) : ℝ) := hi
      simp only [gridSlope, gridBaseCoordinates, ite_eq_left hi, ite_eq_left he,
        ite_eq_left h]
    · have h : ¬ (i = j ∨ i = k) := by
        rintro (rfl | rfl) <;> contradiction
      have he : gridDot i w - γ i ≠ (Int.floor (gridDot i w - γ i) : ℝ) := hi
      simp only [gridSlope, gridBaseCoordinates, ite_eq_right hi, ite_eq_right he,
        ite_eq_right h, Int.cast_add, Int.cast_one, add_zero]
  have hsum : (∑ i : Fin 5, if i = j ∨ i = k then max 0 (gridDot i d) else 0) =
      max 0 (gridDot j d) + max 0 (gridDot k d) := by
    have he (i : Fin 5) :
        (if i = j ∨ i = k then max 0 (gridDot i d) else 0) =
          (if i = j then max 0 (gridDot i d) else 0) +
            (if i = k then max 0 (gridDot i d) else 0) := by
      by_cases hij : i = j
      · simp [hij, hjk]
      · by_cases hik : i = k <;> simp [hij, hik, Ne.symm hjk]
    simp [he, Finset.sum_add_distrib]
  have hb := multigridPotential_min_directional γ z w d hmin
  simp_rw [hs] at hb
  rw [Finset.sum_add_distrib, hsum] at hb
  linarith

@[expose] def pageFaceClosure (n : Grid5) (k l : Fin 5) (z : ℝ × ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
    z = ((pagePoint (fun i => (n i : ℝ))).1 +
        a * (pageDirection k).1 + b * (pageDirection l).1,
      (pagePoint (fun i => (n i : ℝ))).2 +
        a * (pageDirection k).2 + b * (pageDirection l).2)

/-- Every target has a complementary multigrid face at a nonsingular real shift. -/
theorem real_faces_cover_plane_nonsingular (γ : Fin 5 → ℝ) (z : ℝ × ℝ)
    (hn : realShiftNonsingular γ) :
    ∃ (n : Grid5) (j k : Fin 5), j ≠ k ∧
      (∃ t : Fin 5 → ℝ, complementaryCoordinates j k t ∧
        hiddenPoint (fun i => (n i : ℝ) + γ i) = hiddenPoint t) ∧
      pageFaceClosure n j k z := by
  classical
  obtain ⟨w, hw, j, k, hjk, hj, hk⟩ := multigridPotential_min_two_lines γ z
  have honly := hn w j k hjk hj hk
  let n := Grid5.ofFn (gridBaseCoordinates γ w)
  let p := pagePoint (fun i => (n i : ℝ))
  have hbound (d : ℝ × ℝ) : d.1 * (z.1 - p.1) + d.2 * (z.2 - p.2) ≤
      max 0 (d.1 * (pageDirection j).1 + d.2 * (pageDirection j).2) +
        max 0 (d.1 * (pageDirection k).1 + d.2 * (pageDirection k).2) := by
    have hb := multigridPotential_min_two_line_bound γ z w d j k hw hjk hj hk honly
    have hsum : (∑ i, (gridBaseCoordinates γ w i : ℝ) * gridDot i d) =
        d.1 * p.1 + d.2 * p.2 := by
      simp only [p, n, Grid5.get_ofFn, pagePoint, gridDot, pageEmbed,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum] at hb
    dsimp [gridDot, pageEmbed] at hb
    linarith
  obtain ⟨a, b, ha0, ha1, hb0, hb1, hx, hy⟩ :=
    AmmannBeenkerWindow.support_bound_two_generators (z.1 - p.1) (z.2 - p.2)
      (pageDirection j).1 (pageDirection j).2 (pageDirection k).1 (pageDirection k).2
      (by simpa only [mul_comm] using pageDirection_det_ne_zero j k hjk) hbound
  refine ⟨n, j, k, hjk, ?_, a, b, ha0, ha1, hb0, hb1, ?_⟩
  · let t : Fin 5 → ℝ := fun i =>
      (gridBaseCoordinates γ w i : ℝ) - (gridDot i w - γ i)
    have ht : complementaryCoordinates j k t := by
      intro i
      by_cases hi : i = j ∨ i = k
      · have hactive : gridLineActive γ w i := by
          rcases hi with rfl | rfl <;> assumption
        have he : gridDot i w - γ i =
            (Int.floor (gridDot i w - γ i) : ℝ) := hactive
        simp only [hi, ↓reduceIte, t, gridBaseCoordinates, ite_eq_left hactive]
        rw [← he, sub_self]
      · have hactive : ¬ gridLineActive γ w i := fun h => hi (honly i h)
        have he : gridDot i w - γ i ≠
            (Int.floor (gridDot i w - γ i) : ℝ) := hactive
        have hlo := Int.floor_le (gridDot i w - γ i)
        have hlo' := lt_of_le_of_ne hlo (Ne.symm he)
        have hhi := Int.lt_floor_add_one (gridDot i w - γ i)
        simp only [hi, ↓reduceIte, t,
          gridBaseCoordinates, ite_eq_right hactive, Int.cast_add, Int.cast_one]
        constructor <;> linarith
    refine ⟨t, ht, ?_⟩
    have hzero := hiddenPoint_pageEmbed w
    apply Prod.ext
    · have hz := congrArg Prod.fst hzero
      simp only [hiddenPoint, t, n, Grid5.get_ofFn, sub_mul, add_mul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, gridDot] at hz ⊢
      linarith
    · apply Prod.ext
      · have hz := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hzero
        simp only [hiddenPoint, t, n, Grid5.get_ofFn, sub_mul, add_mul,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, gridDot] at hz ⊢
        linarith
      · have hz := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hzero
        simp only [hiddenPoint, t, n, Grid5.get_ofFn,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, gridDot] at hz ⊢
        linarith
  · apply Prod.ext <;> dsimp [p] at hx hy ⊢ <;> linarith

@[expose] noncomputable def pushedGridShift (shift : Grid5) (ε : ℝ) (j : Fin 5) : ℝ :=
  ((shift j : ℝ) + ε * (tieDirection j : ℝ)) / 10000

theorem pushedCoordinates_eq (n shift : Grid5) (ε : ℝ) :
    pushedCoordinates n shift ε = fun j => (n j : ℝ) + pushedGridShift shift ε j := by
  funext j
  simp [pushedCoordinates, shifted_get, pushedGridShift]
  ring

/-- An irrational push excludes triple concurrence, not merely window boundaries. -/
theorem constructive_push_grid_nonsingular (shift : Grid5) (N : Nat) :
    realShiftNonsingular (pushedGridShift shift (Real.sqrt 2 / (N + 1))) := by
  let ε := Real.sqrt 2 / (N + 1)
  let γ := pushedGridShift shift ε
  intro w j k hjk hj hk i hi
  by_contra hnot
  have hij : i ≠ j := fun h => hnot (Or.inl h)
  have hik : i ≠ k := fun h => hnot (Or.inr h)
  obtain ⟨a, b, hab, hia, hib, habcover⟩ := complementary_pair j k i hjk hij hik
  let n := Grid5.ofFn (fun r => Int.floor (gridDot r w - γ r))
  have hdot : facetDotReal a b (pushedCoordinates n shift ε) = 0 := by
    calc
      facetDotReal a b (pushedCoordinates n shift ε) =
          facetDotReal a b (pageEmbed w) := by
        unfold facetDotReal
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : r = j ∨ r = k ∨ r = i
        · have hactive : gridLineActive γ w r := by
            rcases hr with rfl | rfl | rfl <;> assumption
          have he : gridDot r w - γ r =
              (Int.floor (gridDot r w - γ r) : ℝ) := hactive
          rw [pushedCoordinates_eq]
          simp only [n, Grid5.get_ofFn]
          congr 1
          change (Int.floor (gridDot r w - γ r) : ℝ) + γ r = gridDot r w
          linarith
        · have hrj : r ≠ j := fun h => hr (Or.inl h)
          have hrk : r ≠ k := fun h => hr (Or.inr (Or.inl h))
          have hri : r ≠ i := fun h => hr (Or.inr (Or.inr h))
          rcases habcover r hrj hrk hri with ha | hb
          · simp [ha, (facetCoefficient_active a b).1]
          · simp [hb, (facetCoefficient_active a b).2]
      _ = 0 := facetDotReal_pageEmbed a b w
  rw [facetDotReal_pushed] at hdot
  have hz : (facetDot a b (shifted n shift)).toReal +
      ε * (facetDot a b tieDirection).toReal = 0 := by linarith
  exact constructive_push_margin_ne_zero N _ _
    (tieDirection_transverse (a, b) ((mem_facePairs_iff a b).mpr hab)) hz

theorem fourWindow_swap (n : Fin 5 → ℝ) (k l : Fin 5) :
    fourWindow n k l ↔ fourWindow n l k := by
  have h (k l : Fin 5) (s u : Bool) :
      corner n k l s u = corner n l k u s := by
    funext j
    simp only [corner]
    ring
  constructor <;> intro hw s u
  · rw [← h]
    exact hw u s
  · rw [h]
    exact hw u s

theorem pageFaceClosure_swap (n : Grid5) (k l : Fin 5) (z : ℝ × ℝ) :
    pageFaceClosure n k l z ↔ pageFaceClosure n l k z := by
  have h (k l : Fin 5) : pageFaceClosure n k l z → pageFaceClosure n l k z := by
    rintro ⟨a, b, ha0, ha1, hb0, hb1, hz⟩
    refine ⟨b, a, hb0, hb1, ha0, ha1, ?_⟩
    rw [hz]
    apply Prod.ext <;> dsimp <;> ring
  exact ⟨h k l, h l k⟩

theorem constructive_push_faces_cover_plane (shift : Grid5) (N : Nat) (z : ℝ × ℝ) :
    ∃ tile : Tile,
      fourWindow (pushedCoordinates tile.base shift (Real.sqrt 2 / (N + 1)))
        tile.k tile.l ∧ pageFaceClosure tile.base tile.k tile.l z := by
  let ε := Real.sqrt 2 / (N + 1)
  obtain ⟨n, j, k, hjk, ht, hz⟩ := real_faces_cover_plane_nonsingular
    (pushedGridShift shift ε) z (constructive_push_grid_nonsingular shift N)
  have hw := (fourWindow_iff_complementary_coordinates _ j k hjk).mpr ht
  rw [← pushedCoordinates_eq] at hw
  by_cases hjk' : j < k
  · exact ⟨⟨n, j, k, hjk'⟩, hw, hz⟩
  · have hkj : k < j := lt_of_le_of_ne (le_of_not_gt hjk') (Ne.symm hjk)
    exact ⟨⟨n, k, j, hkj⟩, (fourWindow_swap _ j k).mp hw,
      (pageFaceClosure_swap n j k z).mp hz⟩

@[expose] noncomputable def recoverBase (shift : Grid5) (z : ℝ × ℝ)
    (k l j : Fin 5) (p : ℝ × ℝ × (Fin 5 → ℝ) × ℝ) : ℝ :=
  let a := p.1
  let b := p.2.1
  let c := p.2.2.1
  let ε := p.2.2.2
  let h := hiddenPoint (fun i => c i - pushedGridShift shift ε i)
  (2 / 5) * ((z.1 - a * (pageDirection k).1 - b * (pageDirection l).1) *
      (pageDirection j).1 +
    (z.2 - a * (pageDirection k).2 - b * (pageDirection l).2) *
      (pageDirection j).2) +
    (2 / 5) * (h.1 * (hiddenDirection j).1 + h.2.1 * (hiddenDirection j).2.1) +
    h.2.2 / 5

theorem recoverBase_eq (n shift : Grid5) (z : ℝ × ℝ) (k l j : Fin 5)
    (a b ε : ℝ) (c : Fin 5 → ℝ)
    (hh : hiddenPoint (pushedCoordinates n shift ε) = hiddenPoint c)
    (hz : z = ((pagePoint (fun i => (n i : ℝ))).1 +
        a * (pageDirection k).1 + b * (pageDirection l).1,
      (pagePoint (fun i => (n i : ℝ))).2 +
        a * (pageDirection k).2 + b * (pageDirection l).2)) :
    (n j : ℝ) = recoverBase shift z k l j (a, b, c, ε) := by
  have hp : pagePoint (fun i => (n i : ℝ)) =
      (z.1 - a * (pageDirection k).1 - b * (pageDirection l).1,
        z.2 - a * (pageDirection k).2 - b * (pageDirection l).2) := by
    apply Prod.ext
    · have h := congrArg Prod.fst hz
      dsimp at h ⊢
      linarith
    · have h := congrArg Prod.snd hz
      dsimp at h ⊢
      linarith
  have hhidden : hiddenPoint (fun i => (n i : ℝ)) =
      hiddenPoint (fun i => c i - pushedGridShift shift ε i) := by
    rw [pushedCoordinates_eq] at hh
    apply Prod.ext
    · have h := congrArg Prod.fst hh
      simp only [hiddenPoint, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib] at h ⊢
      linarith
    · apply Prod.ext
      · have h := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hh
        simp only [hiddenPoint, add_mul, sub_mul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib] at h ⊢
        linarith
      · have h := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hh
        simp only [hiddenPoint, Finset.sum_add_distrib,
          Finset.sum_sub_distrib] at h ⊢
        linarith
  have h := projection_reconstruction (fun i => (n i : ℝ)) j
  rw [hp, hhidden] at h
  exact h

/-- A compact coordinate family uniformly bounds all pushed covering faces.
The bound is independent of the particular push in {lean}`[0,1]`. -/
theorem pushed_face_base_bound (shift : Grid5) (z : ℝ × ℝ) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ tile : Tile,
      fourWindow (pushedCoordinates tile.base shift ε) tile.k tile.l →
      pageFaceClosure tile.base tile.k tile.l z →
      ∀ j, -M ≤ tile.base j ∧ tile.base j ≤ M := by
  let box : Set (ℝ × ℝ × (Fin 5 → ℝ) × ℝ) :=
    Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hbox : IsCompact box := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hnonempty : box.Nonempty := by
    refine ⟨(0, 0, 0, 0), ?_⟩
    simp [box]
  have hb (q : Fin 5 × Fin 5 × Fin 5) :
      ∃ B : ℝ, ∀ p ∈ box, |recoverBase shift z q.1 q.2.1 q.2.2 p| ≤ B := by
    have hf : Continuous (fun p => |recoverBase shift z q.1 q.2.1 q.2.2 p|) := by
      unfold recoverBase hiddenPoint pushedGridShift
      fun_prop
    obtain ⟨p, hp, hmax⟩ := hbox.exists_isMaxOn hnonempty hf.continuousOn
    exact ⟨_, fun p hp => hmax hp⟩
  choose B hB using hb
  obtain ⟨M, hM⟩ := exists_nat_gt (∑ q, |B q|)
  refine ⟨M, by exact_mod_cast Nat.zero_le M, ?_⟩
  intro ε he0 he1 tile hw hz j
  obtain ⟨c, hc, hh⟩ := (fourWindow_iff_complementary_coordinates _ tile.k tile.l
    (ne_of_lt tile.ordered)).mp hw
  obtain ⟨a, b, ha0, ha1, hb0, hb1, hz⟩ := hz
  have hc' : c ∈ Set.Icc (0 : Fin 5 → ℝ) 1 := by
    constructor <;> intro i
    all_goals
      have hi := hc i
      split at hi
      · simp [hi]
      · first | exact hi.1.le | exact hi.2.le
  have hparam : (a, b, c, ε) ∈ box := ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hc', he0, he1⟩
  have hrec := recoverBase_eq tile.base shift z tile.k tile.l j a b ε c hh hz
  have hv := hB (tile.k, tile.l, j) _ hparam
  rw [← hrec] at hv
  have hsingle : |B (tile.k, tile.l, j)| ≤ ∑ q, |B q| :=
    Finset.single_le_sum (fun q _ => abs_nonneg (B q)) (Finset.mem_univ _)
  have hval : |(tile.base j : ℝ)| < (M : ℝ) := by
    linarith [le_abs_self (B (tile.k, tile.l, j))]
  have hlo : -(M : ℝ) ≤ (tile.base j : ℝ) := by
    linarith [neg_abs_le (tile.base j : ℝ)]
  have hhi : (tile.base j : ℝ) ≤ (M : ℝ) := by
    linarith [le_abs_self (tile.base j : ℝ)]
  constructor
  · exact_mod_cast hlo
  · exact_mod_cast hhi

/-- Every exact shift, including singular shifts, covers the whole page plane. -/
theorem accepted_faces_cover_plane (shift : Grid5) (z : ℝ × ℝ) :
    ∃ tile : Tile, faceAccepted tile.base shift tile.k tile.l = true ∧
      pageFaceClosure tile.base tile.k tile.l z := by
  obtain ⟨M, hM, hbound⟩ := pushed_face_base_bound shift z
  let query : Query := ⟨Grid5.ofFn (fun _ => -M), Grid5.ofFn (fun _ => M)⟩
  have hquery : query.valid = true := by
    have hm : -M ≤ M := by omega
    simp [query, Query.valid, hm]
  let points := (boxPoints query).flatMap fun n =>
    (tilesAt n).flatMap fun t => [t.base, gridAdd t.base (gridStep t.k),
      gridAdd t.base (gridStep t.l), gridAdd (gridAdd t.base (gridStep t.k)) (gridStep t.l)]
  obtain ⟨δ, hδ, hstable⟩ := acceptedTieBreak_stable points shift
  obtain ⟨N, he, heδ⟩ := exists_small_constructive_push (min δ 1)
    (lt_min hδ (by norm_num))
  let ε := Real.sqrt 2 / (N + 1)
  have he1 : ε < 1 := lt_of_lt_of_le heδ (min_le_right _ _)
  have hed : ε < δ := lt_of_lt_of_le heδ (min_le_left _ _)
  obtain ⟨tile, hw, hz⟩ := constructive_push_faces_cover_plane shift N z
  have hbase : tile.base ∈ boxPoints query :=
    (mem_boxPoints query hquery tile.base).mpr (by
      simpa [query] using hbound ε he.le he1.le tile hw hz)
  have hpoints (q : Grid5)
      (hq : q ∈ [tile.base, gridAdd tile.base (gridStep tile.k),
        gridAdd tile.base (gridStep tile.l),
        gridAdd (gridAdd tile.base (gridStep tile.k)) (gridStep tile.l)]) :
      q ∈ points :=
    List.mem_flatMap.mpr ⟨tile.base, hbase,
      List.mem_flatMap.mpr ⟨tile, (mem_tilesAt _ tile).mpr rfl, hq⟩⟩
  have haccepted (q : Grid5) (hq : q ∈ points)
      (hwin : strictWindow (pushedCoordinates q shift ε)) :
      accepted q shift = true :=
    (hstable ε he hed q hq).mpr ((pushedWindow q shift ε).mpr hwin)
  obtain ⟨h0, h1, h2, h3⟩ := (pushedFace_iff tile.base shift tile.k tile.l ε).mp hw
  have ha0 := haccepted _ (hpoints _ (by simp)) h0
  have ha1 := haccepted _ (hpoints _ (by simp)) h1
  have ha2 := haccepted _ (hpoints _ (by simp)) h2
  have ha3 := haccepted _ (hpoints _ (by simp)) h3
  exact ⟨tile, by simp [faceAccepted, ha0, ha1, ha2, ha3], hz⟩

end Tessella.Exact.PenroseWindow
