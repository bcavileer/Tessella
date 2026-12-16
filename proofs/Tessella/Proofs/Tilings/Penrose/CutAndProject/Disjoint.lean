module

public import Tessella.Proofs.Tilings.Penrose.CutAndProject.FaceDomain
import Tessella.Proofs.Tilings.AmmannBeenker.Geometry

/-! Separation of complementary Penrose faces, including exact tie-break shifts. -/

public section

namespace Tessella.Exact.PenroseWindow

open scoped BigOperators

@[expose] def pageFaceCoordinates (k l : Fin 5) (a : Fin 5 → ℝ) : Prop :=
  ∀ j, if j = k ∨ j = l then 0 < a j ∧ a j < 1 else a j = 0

@[expose] noncomputable def pageFaceInterior (n : Grid5) (k l : Fin 5)
    (z : ℝ × ℝ) : Prop :=
  ∃ a : Fin 5 → ℝ, pageFaceCoordinates k l a ∧
    pagePoint (fun j => (n j : ℝ) + a j) = z

theorem projection_orthogonal (p q : Fin 5 → ℝ)
    (hp : pagePoint p = (0, 0)) (hq : hiddenPoint q = (0, 0, 0)) :
    (∑ j, p j * q j) = 0 := by
  have hqj (j : Fin 5) : q j = (2 / 5) * pageEmbed (pagePoint q) j := by
    rw [projection_reconstruction q j, hq]
    simp [pageEmbed]
  calc
    (∑ j, p j * q j) =
        (2 / 5) * ((pagePoint p).1 * (pagePoint q).1 +
          (pagePoint p).2 * (pagePoint q).2) := by
      simp_rw [hqj]
      simp only [pageEmbed, pagePoint]
      ring_nf
      simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = 0 := by rw [hp]; simp

/-- The scalar separation argument is independent of the lattice dimension. -/
theorem complementary_faces_separated (m : Fin 5 → ℤ) (a b c d : Fin 5 → ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j < 1) (hb : ∀ j, 0 ≤ b j ∧ b j < 1)
    (hc : ∀ j, 0 ≤ c j ∧ c j < 1) (hd : ∀ j, 0 ≤ d j ∧ d j < 1)
    (hac : ∀ j, a j * c j = 0) (hbd : ∀ j, b j * d j = 0)
    (hp : pagePoint (fun j => (m j : ℝ) + a j - b j) = (0, 0))
    (hq : hiddenPoint (fun j => (m j : ℝ) - c j + d j) = (0, 0, 0)) :
    ∀ j, m j = 0 ∧ a j * d j = 0 ∧ b j * c j = 0 := by
  have hsep (j : Fin 5) :=
    AmmannBeenkerWindow.complementary_coordinate_separation (m j)
      (a j) (b j) (c j) (d j) (ha j) (hb j) (hc j) (hd j) (hac j) (hbd j)
  have hsum := projection_orthogonal _ _ hp hq
  have hz : ∀ j, ((m j : ℝ) + a j - b j) *
      ((m j : ℝ) - c j + d j) = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) => (hsep j).1)).mp hsum
    exact fun j => h j (Finset.mem_univ j)
  exact fun j => (hsep j).2 (hz j)

theorem faceDomains_interior_unique (n p : Grid5) (γ : Fin 5 → ℝ)
    (k l r s : Fin 5) (hkl : k < l) (hrs : r < s)
    (hc : ∃ c : Fin 5 → ℝ, complementaryCoordinates k l c ∧
      hiddenPoint (fun j => (n j : ℝ) + γ j) = hiddenPoint c)
    (hd : ∃ d : Fin 5 → ℝ, complementaryCoordinates r s d ∧
      hiddenPoint (fun j => (p j : ℝ) + γ j) = hiddenPoint d)
    (z : ℝ × ℝ) (hi : pageFaceInterior n k l z)
    (hj : pageFaceInterior p r s z) : n = p ∧ k = r ∧ l = s := by
  obtain ⟨a, ha, hpa⟩ := hi
  obtain ⟨b, hb, hpb⟩ := hj
  obtain ⟨c, hc, hhc⟩ := hc
  obtain ⟨d, hd, hhd⟩ := hd
  let m : Fin 5 → ℤ := fun j => n j - p j
  have ha' (j : Fin 5) : 0 ≤ a j ∧ a j < 1 := by
    have h := ha j
    split at h
    · exact ⟨h.1.le, h.2⟩
    · simp [h]
  have hb' (j : Fin 5) : 0 ≤ b j ∧ b j < 1 := by
    have h := hb j
    split at h
    · exact ⟨h.1.le, h.2⟩
    · simp [h]
  have hc' (j : Fin 5) : 0 ≤ c j ∧ c j < 1 := by
    have h := hc j
    split at h
    · simp [h]
    · exact ⟨h.1.le, h.2⟩
  have hd' (j : Fin 5) : 0 ≤ d j ∧ d j < 1 := by
    have h := hd j
    split at h
    · simp [h]
    · exact ⟨h.1.le, h.2⟩
  have hac (j : Fin 5) : a j * c j = 0 := by
    have h := ha j
    have h' := hc j
    split at h <;> simp_all
  have hbd (j : Fin 5) : b j * d j = 0 := by
    have h := hb j
    have h' := hd j
    split at h <;> simp_all
  have hp : pagePoint (fun j => (m j : ℝ) + a j - b j) = (0, 0) := by
    have hxy := hpa.trans hpb.symm
    apply Prod.ext
    · have h := congrArg Prod.fst hxy
      simp only [pagePoint, m, Int.cast_sub, add_mul, sub_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib] at h ⊢
      linarith
    · have h := congrArg Prod.snd hxy
      simp only [pagePoint, m, Int.cast_sub, add_mul, sub_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib] at h ⊢
      linarith
  have hq : hiddenPoint (fun j => (m j : ℝ) - c j + d j) = (0, 0, 0) := by
    apply Prod.ext
    · have hn := congrArg Prod.fst hhc
      have hp := congrArg Prod.fst hhd
      simp only [hiddenPoint, m, Int.cast_sub, add_mul, sub_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib] at hn hp ⊢
      linarith
    · apply Prod.ext
      · have hn := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hhc
        have hp := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hhd
        simp only [hiddenPoint, m, Int.cast_sub, add_mul, sub_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib] at hn hp ⊢
        linarith
      · have hn := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hhc
        have hp := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hhd
        simp only [hiddenPoint, m, Int.cast_sub,
          Finset.sum_add_distrib, Finset.sum_sub_distrib] at hn hp ⊢
        linarith
  have hsep := complementary_faces_separated m a b c d ha' hb' hc' hd' hac hbd hp hq
  have hbase : n = p := by
    apply Grid5.ext
    intro j
    exact sub_eq_zero.mp (hsep j).1
  have hsame (j : Fin 5) : (j = k ∨ j = l) ↔ (j = r ∨ j = s) := by
    constructor
    · intro h
      by_contra h'
      have haI := ha j
      have hdI := hd j
      simp [h] at haI
      simp [h'] at hdI
      exact (ne_of_gt (mul_pos haI.1 hdI.1)) (hsep j).2.1
    · intro h
      by_contra h'
      have hbI := hb j
      have hcI := hc j
      simp [h] at hbI
      simp [h'] at hcI
      exact (ne_of_gt (mul_pos hbI.1 hcI.1)) (hsep j).2.2
  have hk := (hsame k).mp (Or.inl rfl)
  have hl := (hsame l).mp (Or.inr rfl)
  have hr := (hsame r).mpr (Or.inl rfl)
  have hs := (hsame s).mpr (Or.inr rfl)
  simp only [Fin.ext_iff, Fin.lt_def] at hk hl hr hs hkl hrs ⊢
  exact ⟨hbase, by omega, by omega⟩

/-- Exact tie-breaking preserves disjoint interiors at every shift. -/
theorem accepted_faces_interior_unique_all (n p shift : Grid5)
    (k l r s : Fin 5) (hkl : k < l) (hrs : r < s)
    (hf : faceAccepted n shift k l = true)
    (hg : faceAccepted p shift r s = true)
    (z : ℝ × ℝ) (hi : pageFaceInterior n k l z)
    (hj : pageFaceInterior p r s z) : n = p ∧ k = r ∧ l = s := by
  let points := [n, gridAdd n (gridStep k), gridAdd n (gridStep l),
    gridAdd (gridAdd n (gridStep k)) (gridStep l),
    p, gridAdd p (gridStep r), gridAdd p (gridStep s),
    gridAdd (gridAdd p (gridStep r)) (gridStep s)]
  obtain ⟨δ, hδ, hstable⟩ := acceptedTieBreak_stable points shift
  let ε := δ / 2
  have he : 0 < ε := by dsimp [ε]; linarith
  have hed : ε < δ := by dsimp [ε]; linarith
  have hwindow (q : Grid5) (hq : q ∈ points) (ha : accepted q shift = true) :
      strictWindow (pushedCoordinates q shift ε) :=
    (pushedWindow q shift ε).mp ((hstable ε he hed q hq).mp ha)
  simp only [faceAccepted, Bool.and_eq_true] at hf hg
  obtain ⟨⟨⟨hf0, hf1⟩, hf2⟩, hf3⟩ := hf
  obtain ⟨⟨⟨hg0, hg1⟩, hg2⟩, hg3⟩ := hg
  have hfn := pushedFace n shift k l ε
    (hwindow n (by simp [points]) hf0)
    (hwindow _ (by simp [points]) hf1)
    (hwindow _ (by simp [points]) hf2)
    (hwindow _ (by simp [points]) hf3)
  have hfp := pushedFace p shift r s ε
    (hwindow p (by simp [points]) hg0)
    (hwindow _ (by simp [points]) hg1)
    (hwindow _ (by simp [points]) hg2)
    (hwindow _ (by simp [points]) hg3)
  have hn := (fourWindow_iff_complementary_coordinates _ k l (ne_of_lt hkl)).mp hfn
  have hp := (fourWindow_iff_complementary_coordinates _ r s (ne_of_lt hrs)).mp hfp
  let γ : Fin 5 → ℝ := fun j => ((shift j : ℝ) + ε * (tieDirection j : ℝ)) / 10000
  have hpush (q : Grid5) : pushedCoordinates q shift ε =
      fun j => (q j : ℝ) + γ j := by
    funext j
    simp [pushedCoordinates, shifted_get, γ]
    ring
  rw [hpush] at hn hp
  exact faceDomains_interior_unique n p γ k l r s hkl hrs hn hp z hi hj

theorem generated_faces_interior_unique (query : Query) (shift : Grid5)
    (maxCandidates maxTiles : ℕ) (result : Array Tile)
    (h : generateBox query shift maxCandidates maxTiles = some result)
    (t u : Tile) (ht : t ∈ result) (hu : u ∈ result)
    (z : ℝ × ℝ) (hi : pageFaceInterior t.base t.k t.l z)
    (hj : pageFaceInterior u.base u.k u.l z) : t = u := by
  have ht' := (mem_generateBox_iff query shift maxCandidates maxTiles result h t).mp ht
  have hu' := (mem_generateBox_iff query shift maxCandidates maxTiles result h u).mp hu
  obtain ⟨hn, hk, hl⟩ := accepted_faces_interior_unique_all t.base u.base shift
    t.k t.l u.k u.l t.ordered u.ordered ht'.2 hu'.2 z hi hj
  cases t
  cases u
  simp_all

end Tessella.Exact.PenroseWindow
