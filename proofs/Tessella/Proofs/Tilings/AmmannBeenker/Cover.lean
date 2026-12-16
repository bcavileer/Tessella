module

public import Tessella.Proofs.Tilings.AmmannBeenker.Potential
public import Tessella.Proofs.Tilings.AmmannBeenker.Disjoint
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.FinCases

/-! Coverage lemmas for the Ammann–Beenker cut-and-project construction. -/

public section

namespace Tessella.Exact.AmmannBeenkerWindow

open Filter Set Tessella.Proofs.CutAndProject
open scoped BigOperators Topology

/-- The one-sided directional slope of the grid potential. -/
@[expose] noncomputable def gridSlope (s h : ℝ) : ℝ :=
  if s = (Int.floor s : ℝ) then (Int.floor s : ℝ) * h + max 0 h
  else ((Int.floor s : ℝ) + 1) * h

theorem gridPotential_step (s h : ℝ) :
    ∃ δ > 0, ∀ τ, 0 < τ → τ < δ →
      gridPotential (s + τ * h) = gridPotential s + τ * gridSlope s h := by
  by_cases he : s = (Int.floor s : ℝ)
  · obtain ⟨δ, hδ, ht⟩ := gridPotential_step_integer (Int.floor s) h
    refine ⟨δ, hδ, ?_⟩
    intro τ hτ hτδ
    change gridPotential (s + τ * h) =
      gridPotential s + τ * (if s = (Int.floor s : ℝ)
        then (Int.floor s : ℝ) * h + max 0 h else ((Int.floor s : ℝ) + 1) * h)
    split
    · have hstep := ht τ hτ hτδ
      rw [← he] at hstep
      rw [← he]
      exact hstep
    · contradiction
  · have hlo : ((Int.floor s + 1 : ℤ) : ℝ) - 1 < s := by
      push_cast
      have h := Int.floor_le s
      have : (Int.floor s : ℝ) < s := lt_of_le_of_ne h (Ne.symm he)
      linarith
    have hhi : s < ((Int.floor s + 1 : ℤ) : ℝ) := by
      push_cast
      exact Int.lt_floor_add_one s
    obtain ⟨δ, hδ, ht⟩ := gridPotential_step_inside (Int.floor s + 1) s h hlo hhi
    refine ⟨δ, hδ, ?_⟩
    intro τ hτ hτδ
    simpa [gridSlope, he] using ht τ hτ hτδ

/-- A global minimum has nonnegative one-sided directional slope. -/
theorem multigridPotential_min_directional (γ : Fin 4 → ℝ) (z w d : ℝ × ℝ)
    (hmin : ∀ v, multigridPotential γ z w ≤ multigridPotential γ z v) :
    d.1 * z.1 + d.2 * z.2 ≤
      ∑ j : Fin 4, gridSlope (gridDot j w - γ j) (gridDot j d) := by
  obtain ⟨δ0, hp0, hs0⟩ := gridPotential_step (gridDot 0 w - γ 0) (gridDot 0 d)
  obtain ⟨δ1, hp1, hs1⟩ := gridPotential_step (gridDot 1 w - γ 1) (gridDot 1 d)
  obtain ⟨δ2, hp2, hs2⟩ := gridPotential_step (gridDot 2 w - γ 2) (gridDot 2 d)
  obtain ⟨δ3, hp3, hs3⟩ := gridPotential_step (gridDot 3 w - γ 3) (gridDot 3 d)
  let δ := min (min δ0 δ1) (min δ2 δ3)
  have hδ : 0 < δ := lt_min (lt_min hp0 hp1) (lt_min hp2 hp3)
  let τ := δ / 2
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have ht : τ < δ := by dsimp [τ]; linarith
  have ht0 : τ < δ0 := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht1 : τ < δ1 := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht2 : τ < δ2 := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht3 : τ < δ3 := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
  have h0 := hs0 τ hτ ht0
  have h1 := hs1 τ hτ ht1
  have h2 := hs2 τ hτ ht2
  have h3 := hs3 τ hτ ht3
  have hm := hmin (w.1 + τ * d.1, w.2 + τ * d.2)
  have hdot : ∀ j, gridDot j (w.1 + τ * d.1, w.2 + τ * d.2) - γ j =
      (gridDot j w - γ j) + τ * gridDot j d := by
    intro j
    simp only [gridDot]
    ring
  simp only [multigridPotential, hdot] at hm
  norm_num [Fin.sum_univ_succ] at hm ⊢
  rw [h0, h1, h2, h3] at hm
  nlinarith

/-- Time to the next grid line along a nonzero direction, starting away from
a grid line. -/
@[expose] noncomputable def gridNextTime (s h : ℝ) : ℝ :=
  if 0 < h then ((Int.floor s : ℝ) + 1 - s) / h
  else (s - (Int.floor s : ℝ)) / (-h)

theorem gridNextTime_pos (s h : ℝ) (hh : h ≠ 0)
    (hs : s ≠ (Int.floor s : ℝ)) : 0 < gridNextTime s h := by
  have hlo : (Int.floor s : ℝ) < s := lt_of_le_of_ne (Int.floor_le s) (Ne.symm hs)
  have hhi := Int.lt_floor_add_one s
  unfold gridNextTime
  split
  · rename_i hp
    exact div_pos (by linarith) hp
  · rename_i hn
    have : h < 0 := lt_of_le_of_ne (le_of_not_gt hn) hh
    exact div_pos (by linarith) (by linarith)

theorem gridNextTime_hits (s h : ℝ) (hh : h ≠ 0) :
    ∃ n : ℤ, s + gridNextTime s h * h = n := by
  unfold gridNextTime
  split
  · rename_i hp
    refine ⟨Int.floor s + 1, ?_⟩
    push_cast
    field_simp
    ring
  · rename_i hn
    have hneg : h < 0 := lt_of_le_of_ne (le_of_not_gt hn) hh
    refine ⟨Int.floor s, ?_⟩
    field_simp
    ring

theorem gridNextTime_within_cell (s h t : ℝ) (hh : h ≠ 0)
    (ht : 0 ≤ t) (htime : t ≤ gridNextTime s h) :
    (Int.floor s : ℝ) ≤ s + t * h ∧ s + t * h ≤ (Int.floor s : ℝ) + 1 := by
  have hlo := Int.floor_le s
  have hhi := Int.lt_floor_add_one s
  unfold gridNextTime at htime
  split at htime
  · rename_i hp
    have hu := (le_div_iff₀ hp).mp htime
    have hm := mul_nonneg ht hp.le
    constructor <;> nlinarith
  · rename_i hn
    have hneg : h < 0 := lt_of_le_of_ne (le_of_not_gt hn) hh
    have hu := (le_div_iff₀ (neg_pos.mpr hneg)).mp htime
    have hm := mul_nonpos_of_nonneg_of_nonpos ht hneg.le
    constructor <;> nlinarith

/-- Along a segment that does not cross the next line, one grid term is affine. -/
theorem gridPotential_affine_to_next (s h t : ℝ) (hh : h ≠ 0)
    (ht : 0 ≤ t) (htime : t ≤ gridNextTime s h) :
    gridPotential (s + t * h) =
      gridPotential s + t * (((Int.floor s : ℝ) + 1) * h) := by
  have hcell := gridNextTime_within_cell s h t hh ht htime
  have hlo := Int.floor_le s
  have hhi := (Int.lt_floor_add_one s).le
  have hnlo : ((Int.floor s + 1 : ℤ) : ℝ) - 1 ≤ s := by push_cast; linarith
  have hnhi : s ≤ ((Int.floor s + 1 : ℤ) : ℝ) := by push_cast; linarith
  have htlo : ((Int.floor s + 1 : ℤ) : ℝ) - 1 ≤ s + t * h := by push_cast; linarith
  have hthi : s + t * h ≤ ((Int.floor s + 1 : ℤ) : ℝ) := by push_cast; linarith
  rw [gridPotential_eq_on_interval (Int.floor s + 1) _ htlo hthi,
    gridPotential_eq_on_interval (Int.floor s + 1) _ hnlo hnhi]
  push_cast
  ring

/-- Choose the first line reached by any nonstationary grid coordinate. -/
theorem firstGridLine {ι : Type*} [Fintype ι] (s h : ι → ℝ)
    (hnonzero : ∃ j, h j ≠ 0)
    (hnonsingular : ∀ j, h j ≠ 0 → s j ≠ (Int.floor (s j) : ℝ)) :
    ∃ t > 0, (∃ j, h j ≠ 0 ∧ ∃ n : ℤ, s j + t * h j = n) ∧
      ∀ j, h j ≠ 0 → t ≤ gridNextTime (s j) (h j) := by
  classical
  let indices : Finset ι := Finset.univ.filter (fun j => h j ≠ 0)
  let times : Finset ℝ := indices.image (fun j => gridNextTime (s j) (h j))
  have htimes : times.Nonempty := by
    obtain ⟨j, hj⟩ := hnonzero
    refine ⟨gridNextTime (s j) (h j), ?_⟩
    exact Finset.mem_image.mpr ⟨j, by simp [indices, hj], rfl⟩
  let t := times.min' htimes
  obtain ⟨k, hk, hkt⟩ := Finset.mem_image.mp (Finset.min'_mem times htimes)
  have hk' : h k ≠ 0 := (Finset.mem_filter.mp hk).2
  have htpos : 0 < t := by
    dsimp [t]
    rw [← hkt]
    exact gridNextTime_pos (s k) (h k) hk' (hnonsingular k hk')
  refine ⟨t, htpos, ?_, ?_⟩
  · refine ⟨k, hk', ?_⟩
    obtain ⟨n, hn⟩ := gridNextTime_hits (s k) (h k) hk'
    change gridNextTime (s k) (h k) = t at hkt
    exact ⟨n, by rw [← hkt]; exact hn⟩
  · intro j hj
    apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨j, by simp [indices, hj], rfl⟩

/-- Away from a line, or along a direction parallel to it, both one-sided
slopes are given by the same affine piece. -/
theorem gridSlope_eq_affine (s h : ℝ)
    (hn : h ≠ 0 → s ≠ (Int.floor s : ℝ)) :
    gridSlope s h = ((Int.floor s : ℝ) + 1) * h := by
  by_cases hh : h = 0
  · subst h
    simp [gridSlope]
  · simp [gridSlope, hn hh]

theorem multigridPotential_min_stationary_direction
    (γ : Fin 4 → ℝ) (z w d : ℝ × ℝ)
    (hmin : ∀ v, multigridPotential γ z w ≤ multigridPotential γ z v)
    (hn : ∀ j, gridDot j d ≠ 0 →
      gridDot j w - γ j ≠ (Int.floor (gridDot j w - γ j) : ℝ)) :
    (∑ j : Fin 4, ((Int.floor (gridDot j w - γ j) : ℝ) + 1) * gridDot j d) =
      d.1 * z.1 + d.2 * z.2 := by
  have hp := multigridPotential_min_directional γ z w d hmin
  let nd : ℝ × ℝ := (-d.1, -d.2)
  have hm := multigridPotential_min_directional γ z w nd hmin
  have hnd : ∀ j, gridDot j nd = -gridDot j d := by
    intro j
    simp [nd, gridDot]
    ring
  have hs : ∀ j, gridSlope (gridDot j w - γ j) (gridDot j d) =
      ((Int.floor (gridDot j w - γ j) : ℝ) + 1) * gridDot j d := by
    intro j
    exact gridSlope_eq_affine _ _ (hn j)
  have hs' : ∀ j, gridSlope (gridDot j w - γ j) (gridDot j nd) =
      -(((Int.floor (gridDot j w - γ j) : ℝ) + 1) * gridDot j d) := by
    intro j
    rw [gridSlope_eq_affine]
    · rw [hnd]
      ring
    · rw [hnd]
      intro hj
      exact hn j (by simpa using hj)
  simp only [hs] at hp
  simp only [hs', Finset.sum_neg_distrib, nd] at hm
  linarith

/-- A minimizer can be moved to the first line met in a direction parallel
to every line already passing through it. -/
theorem multigridPotential_min_first_line
    (γ : Fin 4 → ℝ) (z w d : ℝ × ℝ)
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
  have hdot : ∀ j, gridDot j (w.1 + t * d.1, w.2 + t * d.2) - γ j =
      s j + t * h j := by
    intro j
    dsimp [s, h, gridDot]
    ring
  have hpiece : ∀ j, gridPotential (s j + t * h j) =
      gridPotential (s j) + t * (((Int.floor (s j) : ℝ) + 1) * h j) := by
    intro j
    by_cases hj : h j = 0
    · simp [hj]
    · exact gridPotential_affine_to_next _ _ _ hj ht.le (hbound j hj)
  have heq : multigridPotential γ z (w.1 + t * d.1, w.2 + t * d.2) =
      multigridPotential γ z w := by
    simp only [multigridPotential, hdot, hpiece, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    change (∑ j : Fin 4, gridPotential (s j)) +
      t * (∑ j : Fin 4, ((Int.floor (s j) : ℝ) + 1) * h j) -
        ((w.1 + t * d.1) * z.1 + (w.2 + t * d.2) * z.2) =
      (∑ j : Fin 4, gridPotential (s j)) - (w.1 * z.1 + w.2 * z.2)
    change (∑ j : Fin 4, ((Int.floor (s j) : ℝ) + 1) * h j) =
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

@[expose] noncomputable def gridLineActive (γ : Fin 4 → ℝ) (w : ℝ × ℝ)
    (j : Fin 4) : Prop :=
  gridDot j w - γ j = (Int.floor (gridDot j w - γ j) : ℝ)

@[expose] noncomputable def gridLineTangent (j : Fin 4) : ℝ × ℝ :=
  (-(pageDirection j).2, (pageDirection j).1)

theorem gridLineTangent_dot_self (j : Fin 4) :
    gridDot j (gridLineTangent j) = 0 := by
  simp [gridDot, gridLineTangent]
  ring

theorem gridLineTangent_dot_ne (j k : Fin 4) (h : k ≠ j) :
    gridDot k (gridLineTangent j) ≠ 0 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases j <;> fin_cases k <;>
    simp_all [gridDot, gridLineTangent, pageDirection] <;>
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem multigridPotential_min_two_lines
    (γ : Fin 4 → ℝ) (z : ℝ × ℝ) :
    ∃ w, (∀ v, multigridPotential γ z w ≤ multigridPotential γ z v) ∧
      ∃ j k, j ≠ k ∧ gridLineActive γ w j ∧ gridLineActive γ w k := by
  obtain ⟨w, hw⟩ := multigridPotential_exists_minimizer γ z
  have hline : ∃ w, (∀ v, multigridPotential γ z w ≤ multigridPotential γ z v) ∧
      ∃ j, gridLineActive γ w j := by
    by_cases h : ∃ j, gridLineActive γ w j
    · exact ⟨w, hw, h⟩
    · have hmove : ∃ j, gridDot j (1, 0) ≠ 0 := by
        refine ⟨0, ?_⟩
        norm_num [gridDot, pageDirection]
      have hn : ∀ j, gridDot j (1, 0) ≠ 0 →
          gridDot j w - γ j ≠ (Int.floor (gridDot j w - γ j) : ℝ) := by
        intro j _
        exact fun hj => h ⟨j, hj⟩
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
      fin_cases j
      all_goals first
        | exact ⟨1, gridLineTangent_dot_ne _ _ (by decide)⟩
        | exact ⟨0, gridLineTangent_dot_ne _ _ (by decide)⟩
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
        dsimp [w', gridDot, gridLineTangent]
        ring
      simpa [gridLineActive, hd] using hj
    have hk' : gridLineActive γ w' k := by
      dsimp [gridLineActive, w']
      rw [hhit]
      simp
    exact ⟨w', hmin, j, k, Ne.symm hkj, hj', hk'⟩

/-- Integer slopes of the lower affine pieces at the grid coordinates. -/
@[expose] noncomputable def gridBaseCoordinates
    (γ : Fin 4 → ℝ) (w : ℝ × ℝ) (j : Fin 4) : ℤ := by
  classical
  exact if gridLineActive γ w j then Int.floor (gridDot j w - γ j)
    else Int.floor (gridDot j w - γ j) + 1

theorem multigridPotential_min_two_line_bound
    (γ : Fin 4 → ℝ) (z w d : ℝ × ℝ) (j k : Fin 4)
    (hmin : ∀ v, multigridPotential γ z w ≤ multigridPotential γ z v)
    (hjk : j ≠ k) (hj : gridLineActive γ w j) (hk : gridLineActive γ w k)
    (honly : ∀ i, gridLineActive γ w i → i = j ∨ i = k) :
    d.1 * z.1 + d.2 * z.2 ≤
      (∑ i : Fin 4, (gridBaseCoordinates γ w i : ℝ) * gridDot i d) +
        max 0 (gridDot j d) + max 0 (gridDot k d) := by
  classical
  have hs : ∀ i, gridSlope (gridDot i w - γ i) (gridDot i d) =
      (gridBaseCoordinates γ w i : ℝ) * gridDot i d +
        if i = j ∨ i = k then max 0 (gridDot i d) else 0 := by
    intro i
    by_cases hi : gridLineActive γ w i
    · have h : i = j ∨ i = k := honly i hi
      have hi' : gridDot i w - γ i = (Int.floor (gridDot i w - γ i) : ℝ) := hi
      simp only [gridSlope, gridBaseCoordinates, ite_eq_left hi, ite_eq_left hi',
        ite_eq_left h]
    · have h : ¬ (i = j ∨ i = k) := by
        rintro (rfl | rfl) <;> contradiction
      have hi' : gridDot i w - γ i ≠ (Int.floor (gridDot i w - γ i) : ℝ) := hi
      simp only [gridSlope, gridBaseCoordinates, ite_eq_right hi, ite_eq_right hi',
        ite_eq_right h,
        Int.cast_add, Int.cast_one, add_zero]
  have hsum : (∑ i : Fin 4, if i = j ∨ i = k then max 0 (gridDot i d) else 0) =
      max 0 (gridDot j d) + max 0 (gridDot k d) := by
    fin_cases j <;> fin_cases k <;>
      simp_all [Fin.sum_univ_succ] <;> ring
  have hb := multigridPotential_min_directional γ z w d hmin
  simp_rw [hs] at hb
  rw [Finset.sum_add_distrib, hsum] at hb
  linarith

/-- The support inequalities of a two-generator parallelogram imply
membership in that parallelogram. -/
theorem support_bound_two_generators
    (x y ex ey fx fy : ℝ) (hdet : ex * fy - ey * fx ≠ 0)
    (hbound : ∀ d : ℝ × ℝ, d.1 * x + d.2 * y ≤
      max 0 (d.1 * ex + d.2 * ey) + max 0 (d.1 * fx + d.2 * fy)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
      x = a * ex + b * fx ∧ y = a * ey + b * fy := by
  let det := ex * fy - ey * fx
  let u : ℝ × ℝ := (fy / det, -fx / det)
  let v : ℝ × ℝ := (-ey / det, ex / det)
  let a := u.1 * x + u.2 * y
  let b := v.1 * x + v.2 * y
  have hdet' : det ≠ 0 := hdet
  have hu1 : u.1 * ex + u.2 * ey = 1 := by
    dsimp only [u, Prod.fst, Prod.snd]
    field_simp [hdet']
    dsimp [det]
    ring
  have hu0 : u.1 * fx + u.2 * fy = 0 := by
    dsimp [u]
    ring
  have hv0 : v.1 * ex + v.2 * ey = 0 := by
    dsimp [v]
    ring
  have hv1 : v.1 * fx + v.2 * fy = 1 := by
    dsimp only [v, Prod.fst, Prod.snd]
    field_simp [hdet']
    dsimp [det]
    ring
  have ha1 : a ≤ 1 := by
    have h := hbound u
    simpa [a, hu1, hu0] using h
  have ha0 : 0 ≤ a := by
    have h := hbound (-u.1, -u.2)
    have h1 : -u.1 * ex + -u.2 * ey = -1 := by linarith [hu1]
    have h0 : -u.1 * fx + -u.2 * fy = 0 := by linarith [hu0]
    simp only [h1, h0] at h
    norm_num at h
    dsimp [a]
    linarith
  have hb1 : b ≤ 1 := by
    have h := hbound v
    simpa [b, hv0, hv1] using h
  have hb0 : 0 ≤ b := by
    have h := hbound (-v.1, -v.2)
    have h0 : -v.1 * ex + -v.2 * ey = 0 := by linarith [hv0]
    have h1 : -v.1 * fx + -v.2 * fy = -1 := by linarith [hv1]
    simp only [h0, h1] at h
    norm_num at h
    dsimp [b]
    linarith
  refine ⟨a, b, ha0, ha1, hb0, hb1, ?_, ?_⟩
  · dsimp only [a, b, u, v, Prod.fst, Prod.snd]
    field_simp [hdet']
    dsimp [det]
    ring
  · dsimp only [a, b, u, v, Prod.fst, Prod.snd]
    field_simp [hdet']
    dsimp [det]
    ring

/-- No point lies on three distinct grid families. -/
@[expose] def realShiftNonsingular (γ : Fin 4 → ℝ) : Prop :=
  ∀ w j k, j ≠ k → gridLineActive γ w j → gridLineActive γ w k →
    ∀ i, gridLineActive γ w i → i = j ∨ i = k

/-- At a nonsingular shift, each target lies in the closed page
parallelogram associated with a two-line minimizer. -/
theorem nonsingular_multigrid_face (γ : Fin 4 → ℝ) (z : ℝ × ℝ)
    (hnonsingular : realShiftNonsingular γ) :
    ∃ (w : ℝ × ℝ) (j k : Fin 4) (a b : ℝ),
      j ≠ k ∧ 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
      (∀ i, if i = j ∨ i = k then
        (gridBaseCoordinates γ w i : ℝ) = gridDot i w - γ i
        else 0 < (gridBaseCoordinates γ w i : ℝ) - (gridDot i w - γ i) ∧
          (gridBaseCoordinates γ w i : ℝ) - (gridDot i w - γ i) < 1) ∧
      z.1 = (∑ i : Fin 4, (gridBaseCoordinates γ w i : ℝ) * (pageDirection i).1) +
        a * (pageDirection j).1 + b * (pageDirection k).1 ∧
      z.2 = (∑ i : Fin 4, (gridBaseCoordinates γ w i : ℝ) * (pageDirection i).2) +
        a * (pageDirection j).2 + b * (pageDirection k).2 := by
  classical
  obtain ⟨w, hw, j, k, hjk, hj, hk⟩ := multigridPotential_min_two_lines γ z
  have honly := hnonsingular w j k hjk hj hk
  have hdet : (pageDirection j).1 * (pageDirection k).2 -
      (pageDirection j).2 * (pageDirection k).1 ≠ 0 := by
    have h := gridLineTangent_dot_ne j k (Ne.symm hjk)
    simp only [gridDot, gridLineTangent] at h
    intro he
    apply h
    linarith
  let px := ∑ i : Fin 4, (gridBaseCoordinates γ w i : ℝ) * (pageDirection i).1
  let py := ∑ i : Fin 4, (gridBaseCoordinates γ w i : ℝ) * (pageDirection i).2
  have hbound : ∀ d : ℝ × ℝ, d.1 * (z.1 - px) + d.2 * (z.2 - py) ≤
      max 0 (d.1 * (pageDirection j).1 + d.2 * (pageDirection j).2) +
      max 0 (d.1 * (pageDirection k).1 + d.2 * (pageDirection k).2) := by
    intro d
    have hb := multigridPotential_min_two_line_bound γ z w d j k hw hjk hj hk honly
    have hsum : (∑ i : Fin 4, (gridBaseCoordinates γ w i : ℝ) * gridDot i d) =
        d.1 * px + d.2 * py := by
      dsimp [px, py]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [gridDot]
      ring
    rw [hsum] at hb
    dsimp [gridDot] at hb
    nlinarith
  obtain ⟨a, b, ha0, ha1, hb0, hb1, hx, hy⟩ :=
    support_bound_two_generators (z.1 - px) (z.2 - py)
      (pageDirection j).1 (pageDirection j).2 (pageDirection k).1 (pageDirection k).2
      hdet hbound
  refine ⟨w, j, k, a, b, hjk, ha0, ha1, hb0, hb1, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = j ∨ i = k
    · have hactive : gridLineActive γ w i := by
        rcases hi with rfl | rfl <;> assumption
      have he : gridDot i w - γ i = (Int.floor (gridDot i w - γ i) : ℝ) := hactive
      simp only [hi, ↓reduceIte, gridBaseCoordinates, ite_eq_left hactive]
      exact he.symm
    · have hactive : ¬ gridLineActive γ w i := fun h => hi (honly i h)
      have he : gridDot i w - γ i ≠ (Int.floor (gridDot i w - γ i) : ℝ) := hactive
      have hlo := Int.floor_le (gridDot i w - γ i)
      have hlo' := lt_of_le_of_ne hlo (Ne.symm he)
      have hhi := Int.lt_floor_add_one (gridDot i w - γ i)
      simp only [hi, ↓reduceIte, gridBaseCoordinates, ite_eq_right hactive,
        Int.cast_add, Int.cast_one]
      constructor <;> linarith
  · dsimp [px] at hx
    linarith
  · dsimp [py] at hy
    linarith

/-- The complementary coordinates of a nonsingular multigrid face are in
the corresponding strict hidden-space domain. -/
theorem multigrid_face_hidden_domain (γ : Fin 4 → ℝ) (w : ℝ × ℝ) (j k : Fin 4)
    (hjk : j ≠ k)
    (hcoords : ∀ i, if i = j ∨ i = k then
      (gridBaseCoordinates γ w i : ℝ) = gridDot i w - γ i
      else 0 < (gridBaseCoordinates γ w i : ℝ) - (gridDot i w - γ i) ∧
        (gridBaseCoordinates γ w i : ℝ) - (gridDot i w - γ i) < 1) :
    faceDomain (Real.sqrt 2 / 2) (min j.val k.val) (max j.val k.val)
      (∑ i : Fin 4, ((gridBaseCoordinates γ w i : ℝ) + γ i) *
        (hiddenDirection i.val).1)
      (∑ i : Fin 4, ((gridBaseCoordinates γ w i : ℝ) + γ i) *
        (hiddenDirection i.val).2) := by
  let t : Fin 4 → ℝ := fun i =>
    (gridBaseCoordinates γ w i : ℝ) - (gridDot i w - γ i)
  have hjkval : j.val ≠ k.val := by
    intro he
    exact hjk (Fin.ext he)
  have horder : min j.val k.val < max j.val k.val := by omega
  have hupper : max j.val k.val < 4 := by have := j.isLt; have := k.isLt; omega
  apply (faceDomain_iff_coordinates _ _ horder hupper _ _).mpr
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i
    have hequiv : (i.val = min j.val k.val ∨ i.val = max j.val k.val) ↔
        (i = j ∨ i = k) := by
      constructor
      · intro hi
        have hv : i.val = j.val ∨ i.val = k.val := by omega
        rcases hv with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      · rintro (rfl | rfl) <;> omega
    have h := hcoords i
    by_cases hi : i = j ∨ i = k
    · have hp := hequiv.mpr hi
      simp only [hp, ↓reduceIte]
      simp only [hi, ↓reduceIte] at h
      dsimp [t]
      linarith
    · have hp : ¬ (i.val = min j.val k.val ∨ i.val = max j.val k.val) :=
        fun h => hi (hequiv.mp h)
      simpa only [hp, hi, ↓reduceIte, t] using h
  · have ho := (gridDot_hidden_sum w).1
    simp [Fin.sum_univ_succ, hiddenDirection, t] at ho ⊢
    linarith
  · have ho := (gridDot_hidden_sum w).2
    simp [Fin.sum_univ_succ, hiddenDirection, t] at ho ⊢
    linarith

/-- Closed page-face coordinates, including edges and vertices. -/
@[expose] def pageFaceClosure (n : Zeta8) (k l : ℕ) (x y : ℝ) : Prop :=
  ∃ a : Fin 4 → ℝ,
    (∀ i, if i.val = k ∨ i.val = l then 0 ≤ a i ∧ a i ≤ 1 else a i = 0) ∧
    x = (n.c0 : ℝ) + a 0 + (Real.sqrt 2 / 2) * ((n.c1 : ℝ) + a 1) -
      (Real.sqrt 2 / 2) * ((n.c3 : ℝ) + a 3) ∧
    y = (Real.sqrt 2 / 2) * ((n.c1 : ℝ) + a 1) + (n.c2 : ℝ) + a 2 +
      (Real.sqrt 2 / 2) * ((n.c3 : ℝ) + a 3)

theorem multigrid_face_page_closure (γ : Fin 4 → ℝ) (w z : ℝ × ℝ) (j k : Fin 4)
    (a b : ℝ) (hjk : j ≠ k) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hx : z.1 = (∑ i : Fin 4, (gridBaseCoordinates γ w i : ℝ) * (pageDirection i).1) +
      a * (pageDirection j).1 + b * (pageDirection k).1)
    (hy : z.2 = (∑ i : Fin 4, (gridBaseCoordinates γ w i : ℝ) * (pageDirection i).2) +
      a * (pageDirection j).2 + b * (pageDirection k).2) :
    pageFaceClosure
      ⟨gridBaseCoordinates γ w 0, gridBaseCoordinates γ w 1,
        gridBaseCoordinates γ w 2, gridBaseCoordinates γ w 3⟩
      (min j.val k.val) (max j.val k.val) z.1 z.2 := by
  classical
  let t : Fin 4 → ℝ := fun i => if i = j then a else if i = k then b else 0
  have hjkval : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  have hcoords : ∀ i, if i.val = min j.val k.val ∨ i.val = max j.val k.val then
      0 ≤ t i ∧ t i ≤ 1 else t i = 0 := by
    intro i
    have hequiv : (i.val = min j.val k.val ∨ i.val = max j.val k.val) ↔
        (i = j ∨ i = k) := by
      constructor
      · intro hi
        have hv : i.val = j.val ∨ i.val = k.val := by omega
        rcases hv with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      · rintro (rfl | rfl) <;> omega
    by_cases hi : i = j
    · subst i
      simp only [ite_eq_left (hequiv.mpr (Or.inl rfl))]
      simp [t, ha0, ha1]
    · by_cases hi' : i = k
      · subst i
        simp only [ite_eq_left (hequiv.mpr (Or.inr rfl))]
        simp [t, hi, hb0, hb1]
      · have ho : ¬ (i.val = min j.val k.val ∨ i.val = max j.val k.val) :=
          fun h => (hequiv.mp h).elim hi hi'
        simp only [ite_eq_right ho]
        simp [t, hi, hi']
  have hsumx : (∑ i : Fin 4, t i * (pageDirection i).1) =
      a * (pageDirection j).1 + b * (pageDirection k).1 := by
    fin_cases j <;> fin_cases k <;>
      simp_all [Fin.sum_univ_succ, t] <;> ring
  have hsumy : (∑ i : Fin 4, t i * (pageDirection i).2) =
      a * (pageDirection j).2 + b * (pageDirection k).2 := by
    fin_cases j <;> fin_cases k <;>
      simp_all [Fin.sum_univ_succ, t] <;> ring
  refine ⟨t, hcoords, ?_, ?_⟩
  · simp [Fin.sum_univ_succ, pageDirection] at hsumx hx
    linarith
  · simp [Fin.sum_univ_succ, pageDirection] at hsumy hy
    linarith

/-- Grid offsets corresponding to the exact shift's scaled lattice coordinates. -/
@[expose] noncomputable def exactGridShift (shift : Zeta8) : Fin 4 → ℝ :=
  fun i => (latticeCoordinates shift i : ℝ) / 10000

theorem exactGridShift_hidden_projection (n shift : Zeta8) :
    (∑ i : Fin 4, ((latticeCoordinates n i : ℝ) + exactGridShift shift i) *
      (hiddenDirection i.val).1) = hiddenX n shift ∧
    (∑ i : Fin 4, ((latticeCoordinates n i : ℝ) + exactGridShift shift i) *
      (hiddenDirection i.val).2) = hiddenY n shift := by
  simp [Fin.sum_univ_succ, latticeCoordinates, exactGridShift, hiddenDirection,
    hiddenX, hiddenY, shifted, Zeta8.add, Zeta8.scale]
  constructor <;> ring

theorem strictWindow_implies_accepted (n shift : Zeta8)
    (h : strictWindow (Real.sqrt 2 / 2) (hiddenX n shift) (hiddenY n shift)) :
    accepted n shift = true := by
  have hr : ∀ v ∈ realMargins (shifted n shift).c0 (shifted n shift).c1
      (shifted n shift).c2 (shifted n shift).c3, 0 < v := by
    apply (realMargins_iff_strictWindow _ _ _ _).mpr
    simpa [hiddenX, hiddenY] using h
  have hm : ∀ m ∈ margins n shift, 0 < (m.a : ℝ) + m.b * Real.sqrt 2 := by
    simpa [realMargins, margins] using hr
  exact (accepted_iff_strictWindow n shift (fun m hmem => ne_of_gt (hm m hmem))).mpr h

theorem faceDomain_implies_accepted (n shift : Zeta8) (k l : ℕ)
    (hk : k < l) (hl : l < 4)
    (h : faceDomain (Real.sqrt 2 / 2) k l (hiddenX n shift) (hiddenY n shift)) :
    faceAccepted n shift k l = true := by
  have hk4 : k < 4 := by omega
  have hsK := hidden_add_step n shift k hk4
  have hsL := hidden_add_step n shift l hl
  have hsKL := hidden_add_step (n + step k) shift l hl
  rw [hsK.1, hsK.2] at hsKL
  obtain ⟨h0, h1, h2, h3⟩ :=
    (four_strictWindow_iff_domain k l hk hl _ _).mpr h
  have ha0 := strictWindow_implies_accepted n shift h0
  have ha1 : accepted (n + step k) shift = true :=
    strictWindow_implies_accepted _ _ (by simpa [hsK.1, hsK.2] using h1)
  have ha2 : accepted (n + step l) shift = true :=
    strictWindow_implies_accepted _ _ (by simpa [hsL.1, hsL.2] using h2)
  have ha3 : accepted (n + step k + step l) shift = true :=
    strictWindow_implies_accepted _ _ (by simpa [hsKL.1, hsKL.2] using h3)
  simp [faceAccepted, ha0, ha1, ha2, ha3]

/-- Every target is covered by an accepted exact face when the corresponding
real multigrid is nonsingular. -/
theorem accepted_faces_cover_plane_nonsingular (shift : Zeta8) (x y : ℝ)
    (hn : realShiftNonsingular (exactGridShift shift)) :
    ∃ tile : AmmannBeenker.Tile,
      faceAccepted tile.base shift tile.k tile.l = true ∧
      pageFaceClosure tile.base tile.k tile.l x y := by
  let γ := exactGridShift shift
  obtain ⟨w, j, k, a, b, hjk, ha0, ha1, hb0, hb1, hcoords, hx, hy⟩ :=
    nonsingular_multigrid_face γ (x, y) hn
  let n : Zeta8 := ⟨gridBaseCoordinates γ w 0, gridBaseCoordinates γ w 1,
    gridBaseCoordinates γ w 2, gridBaseCoordinates γ w 3⟩
  have hlat : latticeCoordinates n = gridBaseCoordinates γ w := by
    funext i
    fin_cases i <;> rfl
  have horder : min j.val k.val < max j.val k.val := by
    have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    omega
  have hupper : max j.val k.val < 4 := by have := j.isLt; have := k.isLt; omega
  have hdomain := multigrid_face_hidden_domain γ w j k hjk hcoords
  have hprojection := exactGridShift_hidden_projection n shift
  rw [hlat] at hprojection
  change (∑ i : Fin 4, ((gridBaseCoordinates γ w i : ℝ) + γ i) *
      (hiddenDirection i.val).1) = hiddenX n shift ∧
    (∑ i : Fin 4, ((gridBaseCoordinates γ w i : ℝ) + γ i) *
      (hiddenDirection i.val).2) = hiddenY n shift at hprojection
  rw [hprojection.1, hprojection.2] at hdomain
  let tile : AmmannBeenker.Tile := ⟨n, min j.val k.val, max j.val k.val, horder, hupper⟩
  refine ⟨tile, faceDomain_implies_accepted n shift _ _ horder hupper hdomain, ?_⟩
  exact multigrid_face_page_closure γ w (x, y) j k a b hjk ha0 ha1 hb0 hb1 hx hy

/-- Perturbation corresponding to the executable tie-break direction. -/
@[expose] noncomputable def pushedGridShift (shift : Zeta8) (ε : ℝ) : Fin 4 → ℝ :=
  fun i => exactGridShift shift i +
    if i = 0 then 2 * ε / 10000 else if i = 2 then -ε / 10000 else 0

set_option maxHeartbeats 1000000 in
/-- Three fixed grid lines can concur for at most one tie-break push. -/
theorem pushed_grid_triple_unique (shift : Zeta8) (j k l : Fin 4)
    (hjk : j < k) (hkl : k < l)
    (n m p : ℤ) (ε η : ℝ) (w v : ℝ × ℝ)
    (hεj : gridDot j w - pushedGridShift shift ε j = n)
    (hεk : gridDot k w - pushedGridShift shift ε k = m)
    (hεl : gridDot l w - pushedGridShift shift ε l = p)
    (hηj : gridDot j v - pushedGridShift shift η j = n)
    (hηk : gridDot k v - pushedGridShift shift η k = m)
    (hηl : gridDot l v - pushedGridShift shift η l = p) :
    ε = η := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hw1 := congrArg (fun r : ℝ => r * w.1) hs
  have hw2 := congrArg (fun r : ℝ => r * w.2) hs
  have hv1 := congrArg (fun r : ℝ => r * v.1) hs
  have hv2 := congrArg (fun r : ℝ => r * v.2) hs
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    try { omega }
  all_goals
    norm_num [gridDot, pageDirection, pushedGridShift] at hεj hεk hεl hηj hηk hηl
  all_goals
    have hεj' := congrArg (fun r : ℝ => r * Real.sqrt 2) hεj
    have hεk' := congrArg (fun r : ℝ => r * Real.sqrt 2) hεk
    have hεl' := congrArg (fun r : ℝ => r * Real.sqrt 2) hεl
    have hηj' := congrArg (fun r : ℝ => r * Real.sqrt 2) hηj
    have hηk' := congrArg (fun r : ℝ => r * Real.sqrt 2) hηk
    have hηl' := congrArg (fun r : ℝ => r * Real.sqrt 2) hηl
    linarith only [hεj, hεk, hεl, hηj, hηk, hηl, hεj', hεk', hεl',
      hηj', hηk', hηl', hw1, hw2, hv1, hv2, hp]

theorem pushed_grid_triple_unique_unordered (shift : Zeta8) (j k l : Fin 4)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (n m p : ℤ) (ε η : ℝ) (w v : ℝ × ℝ)
    (hεj : gridDot j w - pushedGridShift shift ε j = n)
    (hεk : gridDot k w - pushedGridShift shift ε k = m)
    (hεl : gridDot l w - pushedGridShift shift ε l = p)
    (hηj : gridDot j v - pushedGridShift shift η j = n)
    (hηk : gridDot k v - pushedGridShift shift η k = m)
    (hηl : gridDot l v - pushedGridShift shift η l = p) :
    ε = η := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;> try { contradiction }
  all_goals first
    | exact pushed_grid_triple_unique shift _ _ _ (by decide) (by decide) n m p ε η w v
        hεj hεk hεl hηj hηk hηl
    | exact pushed_grid_triple_unique shift _ _ _ (by decide) (by decide) n p m ε η w v
        hεj hεl hεk hηj hηl hηk
    | exact pushed_grid_triple_unique shift _ _ _ (by decide) (by decide) m n p ε η w v
        hεk hεj hεl hηk hηj hηl
    | exact pushed_grid_triple_unique shift _ _ _ (by decide) (by decide) m p n ε η w v
        hεk hεl hεj hηk hηl hηj
    | exact pushed_grid_triple_unique shift _ _ _ (by decide) (by decide) p n m ε η w v
        hεl hεj hεk hηl hηj hηk
    | exact pushed_grid_triple_unique shift _ _ _ (by decide) (by decide) p m n ε η w v
        hεl hεk hεj hηl hηk hηj

/-- Arbitrarily small positive tie-break pushes can avoid every triple
intersection. -/
theorem exists_nonsingular_tie_push (shift : Zeta8) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε < δ ∧ realShiftNonsingular (pushedGridShift shift ε) := by
  let bad : Set ℝ :=
    ⋃ j : Fin 4, ⋃ k : Fin 4, ⋃ l : Fin 4, ⋃ n : ℤ, ⋃ m : ℤ, ⋃ p : ℤ,
      {ε | j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ ∃ w,
        gridDot j w - pushedGridShift shift ε j = n ∧
        gridDot k w - pushedGridShift shift ε k = m ∧
        gridDot l w - pushedGridShift shift ε l = p}
  have hcount : bad.Countable := by
    dsimp [bad]
    apply Set.countable_iUnion
    intro j
    apply Set.countable_iUnion
    intro k
    apply Set.countable_iUnion
    intro l
    apply Set.countable_iUnion
    intro n
    apply Set.countable_iUnion
    intro m
    apply Set.countable_iUnion
    intro p
    apply Set.Subsingleton.countable
    intro ε hε η hη
    obtain ⟨hjk, hjl, hkl, w, hεj, hεk, hεl⟩ := hε
    obtain ⟨_, _, _, v, hηj, hηk, hηl⟩ := hη
    exact pushed_grid_triple_unique_unordered shift j k l hjk hjl hkl n m p ε η w v
      hεj hεk hεl hηj hηk hηl
  have hnot : ¬ Set.Ioo (0 : ℝ) δ ⊆ bad := by
    intro hsub
    have hc := hcount.mono hsub
    have : δ ≤ 0 := Cardinal.Real.Ioo_countable_iff.mp hc
    linarith
  obtain ⟨ε, hε, hnotbad⟩ := Set.not_subset.mp hnot
  refine ⟨ε, hε.1, hε.2, ?_⟩
  intro w j k hjk hj hk i hi
  by_contra h
  have hij : i ≠ j := fun he => h (Or.inl he)
  have hik : i ≠ k := fun he => h (Or.inr he)
  apply hnotbad
  simp only [bad, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨j, k, i, Int.floor (gridDot j w - pushedGridShift shift ε j),
    Int.floor (gridDot k w - pushedGridShift shift ε k),
    Int.floor (gridDot i w - pushedGridShift shift ε i),
    hjk, Ne.symm hij, Ne.symm hik, w, hj, hk, hi⟩

theorem pushedGridShift_hidden_projection (n shift : Zeta8) (ε : ℝ) :
    (∑ i : Fin 4, ((latticeCoordinates n i : ℝ) + pushedGridShift shift ε i) *
      (hiddenDirection i.val).1) = hiddenX n shift + 2 * ε / 10000 ∧
    (∑ i : Fin 4, ((latticeCoordinates n i : ℝ) + pushedGridShift shift ε i) *
      (hiddenDirection i.val).2) = hiddenY n shift + ε / 10000 := by
  simp [Fin.sum_univ_succ, latticeCoordinates, pushedGridShift, exactGridShift,
    hiddenDirection, hiddenX, hiddenY, shifted, Zeta8.add, Zeta8.scale]
  constructor <;> ring

/-- Every target is covered by a face of a nonsingular pushed real multigrid. -/
theorem pushed_faces_cover_plane_nonsingular (shift : Zeta8) (ε x y : ℝ)
    (hn : realShiftNonsingular (pushedGridShift shift ε)) :
    ∃ tile : AmmannBeenker.Tile,
      faceDomain (Real.sqrt 2 / 2) tile.k tile.l
        (hiddenX tile.base shift + 2 * ε / 10000)
        (hiddenY tile.base shift + ε / 10000) ∧
      pageFaceClosure tile.base tile.k tile.l x y := by
  let γ := pushedGridShift shift ε
  obtain ⟨w, j, k, a, b, hjk, ha0, ha1, hb0, hb1, hcoords, hx, hy⟩ :=
    nonsingular_multigrid_face γ (x, y) hn
  let n : Zeta8 := ⟨gridBaseCoordinates γ w 0, gridBaseCoordinates γ w 1,
    gridBaseCoordinates γ w 2, gridBaseCoordinates γ w 3⟩
  have hlat : latticeCoordinates n = gridBaseCoordinates γ w := by
    funext i
    fin_cases i <;> rfl
  have horder : min j.val k.val < max j.val k.val := by
    have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    omega
  have hupper : max j.val k.val < 4 := by have := j.isLt; have := k.isLt; omega
  have hdomain := multigrid_face_hidden_domain γ w j k hjk hcoords
  have hprojection := pushedGridShift_hidden_projection n shift ε
  rw [hlat] at hprojection
  change (∑ i : Fin 4, ((gridBaseCoordinates γ w i : ℝ) + γ i) *
      (hiddenDirection i.val).1) = hiddenX n shift + 2 * ε / 10000 ∧
    (∑ i : Fin 4, ((gridBaseCoordinates γ w i : ℝ) + γ i) *
      (hiddenDirection i.val).2) = hiddenY n shift + ε / 10000 at hprojection
  rw [hprojection.1, hprojection.2] at hdomain
  let tile : AmmannBeenker.Tile := ⟨n, min j.val k.val, max j.val k.val, horder, hupper⟩
  refine ⟨tile, hdomain, ?_⟩
  exact multigrid_face_page_closure γ w (x, y) j k a b hjk ha0 ha1 hb0 hb1 hx hy

/-- The four lattice coordinates can be recovered from page and hidden
projections. -/
theorem projection_inverse (n : Zeta8) :
    let c := Real.sqrt 2 / 2
    let px := (n.c0 : ℝ) + c * n.c1 - c * n.c3
    let py := c * n.c1 + n.c2 + c * n.c3
    let hx := (n.c0 : ℝ) - c * n.c1 + c * n.c3
    let hy := c * n.c1 - n.c2 + c * n.c3
    2 * (n.c0 : ℝ) = px + hx ∧
      2 * (n.c1 : ℝ) = c * px + c * py - c * hx + c * hy ∧
      2 * (n.c2 : ℝ) = py - hy ∧
      2 * (n.c3 : ℝ) = -c * px + c * py + c * hx + c * hy := by
  have h0 := projection_dot_identity n.c0 n.c1 n.c2 n.c3 1 0 0 0
  have h1 := projection_dot_identity n.c0 n.c1 n.c2 n.c3 0 1 0 0
  have h2 := projection_dot_identity n.c0 n.c1 n.c2 n.c3 0 0 1 0
  have h3 := projection_dot_identity n.c0 n.c1 n.c2 n.c3 0 0 0 1
  dsimp only at h0 h1 h2 h3 ⊢
  constructor
  · linarith
  constructor
  · nlinarith only [h1]
  constructor
  · linarith
  · nlinarith only [h3]

private theorem scalar_unit_bound (c B v : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hv0 : -B ≤ v) (hv1 : v ≤ B) : -B ≤ c * v ∧ c * v ≤ B := by
  have hl := mul_nonneg hc0 (show 0 ≤ v + B by linarith)
  have hu := mul_nonneg hc0 (show 0 ≤ B - v by linarith)
  have hB : 0 ≤ B := by linarith
  have hm := mul_nonneg (show 0 ≤ 1 - c by linarith) hB
  constructor <;> nlinarith

/-- A fixed page point and a bounded tie-break push admit only bounded
lattice-base coordinates. -/
theorem pushed_face_base_bound (shift : Zeta8) (x y : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : Zeta8) (k l : ℕ) (ε : ℝ),
      k < l → l < 4 → 0 < ε → ε < 1 →
      faceDomain (Real.sqrt 2 / 2) k l
        (hiddenX n shift + 2 * ε / 10000) (hiddenY n shift + ε / 10000) →
      pageFaceClosure n k l x y →
      ∀ i : Fin 4, -(2 * B) ≤ (latticeCoordinates n i : ℝ) ∧
        (latticeCoordinates n i : ℝ) ≤ 2 * B := by
  let c := Real.sqrt 2 / 2
  let sx := ((shift.c0 : ℝ) - c * shift.c1 + c * shift.c3) / 10000
  let sy := (c * shift.c1 - shift.c2 + c * shift.c3) / 10000
  let B := |x| + |y| + |sx| + |sy| + 10
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]
    have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hp : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    nlinarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro n k l ε hk hl he he1 hdomain hpage i
  let px := (n.c0 : ℝ) + c * n.c1 - c * n.c3
  let py := c * n.c1 + n.c2 + c * n.c3
  let ux := (n.c0 : ℝ) - c * n.c1 + c * n.c3
  let uy := c * n.c1 - n.c2 + c * n.c3
  have hxid : hiddenX n shift = ux + sx := by
    dsimp [hiddenX, shifted, Zeta8.add, Zeta8.scale, ux, sx, c]
    push_cast
    ring
  have hyid : hiddenY n shift = uy + sy := by
    dsimp [hiddenY, shifted, Zeta8.add, Zeta8.scale, uy, sy, c]
    push_cast
    ring
  have hwindow := ((four_strictWindow_iff_domain k l hk hl _ _).mpr hdomain).1
  have hux : -B ≤ ux ∧ ux ≤ B := by
    have hh := hwindow.2.2.1
    change -c < hiddenX n shift + 2 * ε / 10000 ∧
      hiddenX n shift + 2 * ε / 10000 < 1 + c at hh
    rw [hxid] at hh
    dsimp [B]
    constructor <;> linarith [neg_le_abs sx, le_abs_self sx,
      abs_nonneg x, abs_nonneg y, abs_nonneg sy]
  have huy : -B ≤ uy ∧ uy ≤ B := by
    have hh := hwindow.1
    change -1 < hiddenY n shift + ε / 10000 ∧
      hiddenY n shift + ε / 10000 < 2 * c at hh
    rw [hyid] at hh
    dsimp [B]
    constructor <;> linarith [neg_le_abs sy, le_abs_self sy,
      abs_nonneg x, abs_nonneg y, abs_nonneg sx]
  obtain ⟨a, ha, hax, hay⟩ := hpage
  have ha' : ∀ i, 0 ≤ a i ∧ a i ≤ 1 := by
    intro i
    have h := ha i
    split at h
    · exact h
    · simp [h]
  have hc_a1 := scalar_unit_bound c 1 (a 1) hc0 hc1 (by have := (ha' 1).1; linarith) (ha' 1).2
  have hc_a3 := scalar_unit_bound c 1 (a 3) hc0 hc1 (by have := (ha' 3).1; linarith) (ha' 3).2
  change x = (n.c0 : ℝ) + a 0 + c * ((n.c1 : ℝ) + a 1) -
    c * ((n.c3 : ℝ) + a 3) at hax
  change y = c * ((n.c1 : ℝ) + a 1) + (n.c2 : ℝ) + a 2 +
    c * ((n.c3 : ℝ) + a 3) at hay
  have hpx : -B ≤ px ∧ px ≤ B := by
    dsimp [px, B]
    constructor <;> nlinarith [neg_le_abs x, le_abs_self x, abs_nonneg y,
      abs_nonneg sx, abs_nonneg sy, (ha' 0).1, (ha' 0).2]
  have hpy : -B ≤ py ∧ py ≤ B := by
    dsimp [py, B]
    constructor <;> nlinarith [neg_le_abs y, le_abs_self y, abs_nonneg x,
      abs_nonneg sx, abs_nonneg sy, (ha' 2).1, (ha' 2).2]
  have hcp := scalar_unit_bound c B px hc0 hc1 hpx.1 hpx.2
  have hcq := scalar_unit_bound c B py hc0 hc1 hpy.1 hpy.2
  have hcu := scalar_unit_bound c B ux hc0 hc1 hux.1 hux.2
  have hcv := scalar_unit_bound c B uy hc0 hc1 huy.1 huy.2
  have hinv := projection_inverse n
  change 2 * (n.c0 : ℝ) = px + ux ∧
    2 * (n.c1 : ℝ) = c * px + c * py - c * ux + c * uy ∧
    2 * (n.c2 : ℝ) = py - uy ∧
    2 * (n.c3 : ℝ) = -c * px + c * py + c * ux + c * uy at hinv
  fin_cases i
  · change -(2 * B) ≤ (n.c0 : ℝ) ∧ (n.c0 : ℝ) ≤ 2 * B
    constructor <;> linarith
  · change -(2 * B) ≤ (n.c1 : ℝ) ∧ (n.c1 : ℝ) ≤ 2 * B
    constructor <;> linarith
  · change -(2 * B) ≤ (n.c2 : ℝ) ∧ (n.c2 : ℝ) ≤ 2 * B
    constructor <;> linarith
  · change -(2 * B) ≤ (n.c3 : ℝ) ∧ (n.c3 : ℝ) ≤ 2 * B
    constructor <;> linarith

/-- A finite box of lattice bases. -/
noncomputable def latticeBoxPoints (M : ℤ) : List Zeta8 :=
  let s := Finset.Icc (-M) M
  ((s.product (s.product (s.product s))).image fun q =>
    (⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩ : Zeta8)).toList

theorem mem_latticeBoxPoints (M : ℤ) (n : Zeta8)
    (h : ∀ i : Fin 4, -M ≤ latticeCoordinates n i ∧ latticeCoordinates n i ≤ M) :
    n ∈ latticeBoxPoints M := by
  simp only [latticeBoxPoints, Finset.mem_toList, Finset.mem_image]
  refine ⟨(n.c0, n.c1, n.c2, n.c3), ?_, ?_⟩
  · simp [Finset.mem_product, Finset.mem_Icc]
    exact ⟨h 0, h 1, h 2, h 3⟩
  · cases n
    rfl

/-- Include all possible corners of faces based in a finite lattice box. -/
noncomputable def latticeBoxFaceCorners (M : ℤ) : List Zeta8 :=
  (latticeBoxPoints M).flatMap fun n =>
    [n] ++ (List.range 4).flatMap fun k =>
      [n + step k] ++ (List.range 4).map fun l => n + step k + step l

theorem latticeBoxFaceCorners_mem (M : ℤ) (n : Zeta8) (k l : ℕ)
    (hn : n ∈ latticeBoxPoints M) (hk : k < 4) (hl : l < 4) :
    n ∈ latticeBoxFaceCorners M ∧
      n + step k ∈ latticeBoxFaceCorners M ∧
      n + step l ∈ latticeBoxFaceCorners M ∧
      n + step k + step l ∈ latticeBoxFaceCorners M := by
  have hrange (r : ℕ) (hr : r < 4) : r ∈ List.range 4 := List.mem_range.mpr hr
  have hsingle (r : ℕ) (hr : r < 4) : n + step r ∈ latticeBoxFaceCorners M := by
    apply List.mem_flatMap.mpr
    refine ⟨n, hn, ?_⟩
    simp only [List.mem_append, List.mem_singleton]
    right
    apply List.mem_flatMap.mpr
    exact ⟨r, hrange r hr, by simp⟩
  refine ⟨?_, hsingle k hk, hsingle l hl, ?_⟩
  · apply List.mem_flatMap.mpr
    exact ⟨n, hn, by simp⟩
  · apply List.mem_flatMap.mpr
    refine ⟨n, hn, ?_⟩
    simp only [List.mem_append, List.mem_singleton]
    right
    apply List.mem_flatMap.mpr
    refine ⟨k, hrange k hk, ?_⟩
    simp only [List.mem_append, List.mem_singleton, List.mem_map]
    exact Or.inr ⟨l, hrange l hl, rfl⟩

/-- Accepted cut-and-project faces cover every page point for every exact
shift, including shifts resolved by the executable tie-break. -/
theorem accepted_faces_cover_plane (shift : Zeta8) (x y : ℝ) :
    ∃ tile : AmmannBeenker.Tile,
      faceAccepted tile.base shift tile.k tile.l = true ∧
      pageFaceClosure tile.base tile.k tile.l x y := by
  obtain ⟨B, _, hbounded⟩ := pushed_face_base_bound shift x y
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * B)
  let M : ℤ := N
  let points := latticeBoxFaceCorners M
  obtain ⟨δ, hδ, hstable⟩ := acceptedTieBreak_stable points shift
  obtain ⟨ε, he, hemin, hn⟩ := exists_nonsingular_tie_push shift (min δ 1)
    (lt_min hδ (by norm_num))
  have heδ : ε < δ := lt_of_lt_of_le hemin (min_le_left _ _)
  have he1 : ε < 1 := lt_of_lt_of_le hemin (min_le_right _ _)
  obtain ⟨tile, hdomain, hpage⟩ := pushed_faces_cover_plane_nonsingular shift ε x y hn
  have hbound := hbounded tile.base tile.k tile.l ε tile.ordered tile.upper he he1 hdomain hpage
  have hbox : tile.base ∈ latticeBoxPoints M := by
    apply mem_latticeBoxPoints
    intro i
    have hb := hbound i
    have hlo : -(M : ℝ) ≤ (latticeCoordinates tile.base i : ℝ) := by
      dsimp [M]
      push_cast
      linarith
    have hhi : (latticeCoordinates tile.base i : ℝ) ≤ (M : ℝ) := by
      dsimp [M]
      push_cast
      linarith
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hk : tile.k < 4 := by have := tile.ordered; have := tile.upper; omega
  have hcorners := latticeBoxFaceCorners_mem M tile.base tile.k tile.l hbox hk tile.upper
  have hstepK := hidden_add_step tile.base shift tile.k hk
  have hstepL := hidden_add_step tile.base shift tile.l tile.upper
  have hstepKL := hidden_add_step (tile.base + step tile.k) shift tile.l tile.upper
  rw [hstepK.1, hstepK.2] at hstepKL
  obtain ⟨h0, h1, h2, h3⟩ :=
    (four_strictWindow_iff_domain tile.k tile.l tile.ordered tile.upper _ _).mpr hdomain
  have ha (q : Zeta8) (hq : q ∈ points)
      (hw : strictWindow (Real.sqrt 2 / 2) (hiddenX q shift + 2 * ε / 10000)
        (hiddenY q shift + ε / 10000)) : accepted q shift = true :=
    (hstable ε he heδ q hq).mpr ((pushedWindow q shift ε).mpr hw)
  have ha0 := ha tile.base hcorners.1 h0
  have ha1 := ha (tile.base + step tile.k) hcorners.2.1
    (by simpa only [hstepK.1, hstepK.2, add_assoc, add_comm, add_left_comm] using h1)
  have ha2 := ha (tile.base + step tile.l) hcorners.2.2.1
    (by simpa only [hstepL.1, hstepL.2, add_assoc, add_comm, add_left_comm] using h2)
  have ha3 := ha (tile.base + step tile.k + step tile.l) hcorners.2.2.2
    (by simpa only [hstepKL.1, hstepKL.2, add_assoc, add_comm, add_left_comm] using h3)
  exact ⟨tile, by simp [faceAccepted, ha0, ha1, ha2, ha3], hpage⟩

end Tessella.Exact.AmmannBeenkerWindow
