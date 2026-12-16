module

public import Tessella.Proofs.Tilings.Penrose.CutAndProject.FaceDomain
import Mathlib.Analysis.Convex.Radon

/-! The twenty exact facets describe the hidden projection of the open five-cube. -/

public section

namespace Tessella.Exact.PenroseWindow

open Set
open scoped BigOperators

theorem facet_interval_coordinates (n : Fin 5 → ℝ) (a b : Fin 5)
    (h : (facetLower a b).toReal < facetDotReal a b n ∧
      facetDotReal a b n < (facetUpper a b).toReal) :
    ∃ u : Fin 5 → ℝ, (∀ j, 0 < u j ∧ u j < 1) ∧
      facetDotReal a b u = facetDotReal a b n := by
  let lo := (facetLower a b).toReal
  let hi := (facetUpper a b).toReal
  let v := facetDotReal a b n
  let r := (v - lo) / (hi - lo)
  have hd : 0 < hi - lo := by dsimp [hi, lo] at *; linarith
  have hr0 : 0 < r := div_pos (by dsimp [v, lo]; linarith) hd
  have hr1 : r < 1 := (div_lt_one hd).mpr (by dsimp [v, hi, lo]; linarith)
  let u : Fin 5 → ℝ := fun j => if 0 ≤ (facetCoefficient a b j).toReal then r else 1 - r
  refine ⟨u, ?_, ?_⟩
  · intro j
    dsimp [u]
    split <;> constructor <;> linarith
  · have he (c : ℝ) :
        c * (if 0 ≤ c then r else 1 - r) = min 0 c + r * (max 0 c - min 0 c) := by
      by_cases hc : 0 ≤ c
      · simp [hc, mul_comm]
      · simp [hc, min_def, max_def]; ring
    have hs : facetDotReal a b u = lo + r * (hi - lo) := by
      dsimp only [lo, hi]
      simp only [facetDotReal, u, he, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← facetLower_toReal, ← facetUpper_toReal]
    rw [hs]
    dsimp [r]
    field_simp
    ring

theorem pageEmbed_interpolate (k l : Fin 5) (hkl : k ≠ l) (x y : ℝ) :
    ∃ w : ℝ × ℝ, pageEmbed w k = x ∧ pageEmbed w l = y := by
  let d := (pageDirection k).1 * (pageDirection l).2 -
    (pageDirection l).1 * (pageDirection k).2
  have hd : d ≠ 0 := pageDirection_det_ne_zero k l hkl
  refine ⟨((x * (pageDirection l).2 - y * (pageDirection k).2) / d,
    ((pageDirection k).1 * y - (pageDirection l).1 * x) / d), ?_, ?_⟩
  all_goals
    dsimp [pageEmbed]
    field_simp
    dsimp [d]
    ring

/-- Each three-coordinate slab intersection is certified by its complementary facet. -/
theorem strictWindow_three_slabs (n : Fin 5 → ℝ) (hn : strictWindow n)
    (j k i : Fin 5) (hjk : j ≠ k) (hij : i ≠ j) (hik : i ≠ k) :
    ∃ w : ℝ × ℝ, ∀ r, r = j ∨ r = k ∨ r = i →
      n r - 1 < pageEmbed w r ∧ pageEmbed w r < n r := by
  obtain ⟨a, b, hab, hia, hib, habcover⟩ := complementary_pair j k i hjk hij hik
  obtain ⟨u, hu, hdot⟩ := facet_interval_coordinates n a b (hn a b hab)
  obtain ⟨w, hwj, hwk⟩ := pageEmbed_interpolate j k hjk (n j - u j) (n k - u k)
  have hsum : facetDotReal a b (fun r => n r - u r - pageEmbed w r) = 0 := by
    simp only [facetDotReal, mul_sub, Finset.sum_sub_distrib] at hdot ⊢
    have hz := facetDotReal_pageEmbed a b w
    unfold facetDotReal at hz
    linarith
  have hsingle : facetDotReal a b (fun r => n r - u r - pageEmbed w r) =
      (facetCoefficient a b i).toReal * (n i - u i - pageEmbed w i) := by
    apply Finset.sum_eq_single i
    · intro r _ hri
      by_cases hrj : r = j
      · simp [hrj, hwj]
      by_cases hrk : r = k
      · simp [hrk, hwk]
      · rcases habcover r hrj hrk hri with ha | hb
        · simp [ha, (facetCoefficient_active a b).1]
        · simp [hb, (facetCoefficient_active a b).2]
    · simp
  rw [hsingle] at hsum
  have hwi : pageEmbed w i = n i - u i := by
    have hz := (mul_eq_zero.mp hsum).resolve_left
      (facetCoefficient_off_active a b i (ne_of_lt hab) hia hib)
    linarith
  refine ⟨w, ?_⟩
  intro r hr
  have hur := hu r
  rcases hr with rfl | rfl | rfl
  all_goals first | rw [hwj] | rw [hwk] | rw [hwi]
  all_goals constructor <;> linarith [hur.1, hur.2]

@[expose] noncomputable def pageEval (j : Fin 5) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun := fun w => pageEmbed w j
  map_add' := by intro p q; simp [pageEmbed, Prod.add_def]; ring
  map_smul' := by intro r p; simp [pageEmbed]; ring

/-- Helly's theorem in dimension two converts the ten slabs into a cube witness. -/
theorem strictWindow_iff_projected_cube (n : Fin 5 → ℝ) :
    strictWindow n ↔ ∃ u : Fin 5 → ℝ,
      (∀ j, 0 < u j ∧ u j < 1) ∧ hiddenPoint n = hiddenPoint u := by
  constructor
  · intro hn
    let slabs : Fin 5 → Set (ℝ × ℝ) :=
      fun j => pageEval j ⁻¹' Set.Ioo (n j - 1) (n j)
    have hc (j : Fin 5) : Convex ℝ (slabs j) :=
      (convex_Ioo _ _).linear_preimage (pageEval j)
    have hdim : Module.finrank ℝ (ℝ × ℝ) + 1 = 3 := by
      simp [Module.finrank_prod]
    have hinter : ∀ I ⊆ (Finset.univ : Finset (Fin 5)), I.card =
        Module.finrank ℝ (ℝ × ℝ) + 1 → (⋂ j ∈ I, slabs j).Nonempty := by
      intro I _ hI
      rw [hdim] at hI
      obtain ⟨j, k, i, hjk, hji, hki, rfl⟩ := Finset.card_eq_three.mp hI
      obtain ⟨w, hw⟩ := strictWindow_three_slabs n hn j k i hjk (Ne.symm hji) (Ne.symm hki)
      refine ⟨w, ?_⟩
      simp only [Set.mem_iInter]
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      exact hw r hr
    obtain ⟨w, hw⟩ := Convex.helly_theorem (𝕜 := ℝ) (F := slabs) (s := Finset.univ)
      (by rw [hdim]; simp) (fun j _ => hc j) hinter
    have hwj (j : Fin 5) : n j - 1 < pageEmbed w j ∧ pageEmbed w j < n j :=
      (Set.mem_iInter.mp (Set.mem_iInter.mp hw j)) (Finset.mem_univ j)
    let u : Fin 5 → ℝ := fun j => n j - pageEmbed w j
    refine ⟨u, ?_, ?_⟩
    · intro j
      dsimp [u]
      constructor <;> linarith [(hwj j).1, (hwj j).2]
    · have hz := hiddenPoint_pageEmbed w
      apply Prod.ext
      · have h := congrArg Prod.fst hz
        simp only [hiddenPoint, u, sub_mul, Finset.sum_sub_distrib] at h ⊢
        linarith
      · apply Prod.ext
        · have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hz
          simp only [hiddenPoint, u, sub_mul, Finset.sum_sub_distrib] at h ⊢
          linarith
        · have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hz
          simp only [hiddenPoint, u, Finset.sum_sub_distrib] at h ⊢
          linarith
  · rintro ⟨u, hu, hh⟩ a b hab
    rw [facetDotReal_eq_of_hiddenPoint_eq n u hh, facetLower_toReal, facetUpper_toReal]
    have hj : ∃ j : Fin 5, j ≠ a ∧ j ≠ b := by
      have h : ∀ a b : Fin 5, ∃ j : Fin 5, j ≠ a ∧ j ≠ b := by decide
      exact h a b
    obtain ⟨j, hja, hjb⟩ := hj
    have hjc := facetCoefficient_off_active a b j (ne_of_lt hab) hja hjb
    constructor
    · apply Finset.sum_lt_sum
      · intro i _
        exact (min_mul_max _ _ ⟨(hu i).1.le, (hu i).2.le⟩).1
      · exact ⟨j, Finset.mem_univ _, (min_mul_max_strict _ _ hjc (hu j)).1⟩
    · apply Finset.sum_lt_sum
      · intro i _
        exact (min_mul_max _ _ ⟨(hu i).1.le, (hu i).2.le⟩).2
      · exact ⟨j, Finset.mem_univ _, (min_mul_max_strict _ _ hjc (hu j)).2⟩

@[expose] noncomputable def openWindow : Set (ℝ × ℝ × ℝ) :=
  hiddenPoint '' {u : Fin 5 → ℝ | ∀ j, 0 < u j ∧ u j < 1}

theorem accepted_iff_strictWindow (n shift : Grid5)
    (hn : ∀ p ∈ marginPairs n shift, p.1.toReal ≠ 0) :
    accepted n shift = true ↔ strictWindow (pushedCoordinates n shift 0) := by
  rw [accepted_iff_push_sign, ← pushedWindow]
  simp only [realMargins, List.forall_mem_map, zero_mul, add_zero]
  exact forall_congr' fun p => forall_congr' fun hp => by simp [hn p hp]

/-- Away from exact facet boundaries, acceptance is membership in the projected open cube. -/
theorem accepted_iff_mem_interior (n shift : Grid5)
    (hn : ∀ p ∈ marginPairs n shift, p.1.toReal ≠ 0) :
    accepted n shift = true ↔ hiddenPoint (pushedCoordinates n shift 0) ∈ openWindow := by
  rw [accepted_iff_strictWindow n shift hn, strictWindow_iff_projected_cube]
  simp only [openWindow, Set.mem_image, Set.mem_ofPred_eq, eq_comm]

theorem faceAccepted_iff_complementary_coordinates (n shift : Grid5)
    (k l : Fin 5) (hkl : k ≠ l)
    (hn : ∀ q p, p ∈ marginPairs q shift → p.1.toReal ≠ 0) :
    faceAccepted n shift k l = true ↔
      ∃ t : Fin 5 → ℝ, complementaryCoordinates k l t ∧
        hiddenPoint (pushedCoordinates n shift 0) = hiddenPoint t := by
  have hstrict (q : Grid5) := accepted_iff_strictWindow q shift (hn q)
  simp only [faceAccepted, Bool.and_eq_true, hstrict]
  have h := (pushedFace_iff n shift k l 0).symm.trans
    (fourWindow_iff_complementary_coordinates _ k l hkl)
  simpa only [and_assoc] using h

end Tessella.Exact.PenroseWindow
