module

public import Tessella.Proofs.Tilings.AmmannBeenker.FaceDomain
public import Tessella.Proofs.Tilings.AmmannBeenker.Tie
public import Tessella.Proofs.Tilings.AmmannBeenker.Window

/-! Interior disjointness of accepted cut-and-project faces. -/

public section

namespace Tessella.Exact.AmmannBeenkerWindow

theorem pushedWindow (n shift : Zeta8) (ε : ℝ) :
    (∀ v ∈ realMargins ((shifted n shift).c0 + 2 * ε) (shifted n shift).c1
      ((shifted n shift).c2 - ε) (shifted n shift).c3, 0 < v) ↔
    strictWindow (Real.sqrt 2 / 2) (hiddenX n shift + 2 * ε / 10000)
      (hiddenY n shift + ε / 10000) := by
  have hx : (((shifted n shift).c0 + 2 * ε) -
      (Real.sqrt 2 / 2) * (shifted n shift).c1 +
      (Real.sqrt 2 / 2) * (shifted n shift).c3) / 10000 =
      hiddenX n shift + 2 * ε / 10000 := by
    simp [hiddenX]
    ring
  have hy : ((Real.sqrt 2 / 2) * (shifted n shift).c1 -
      ((shifted n shift).c2 - ε) +
      (Real.sqrt 2 / 2) * (shifted n shift).c3) / 10000 =
      hiddenY n shift + ε / 10000 := by
    simp [hiddenY]
    ring
  rw [realMargins_iff_strictWindow, hx, hy]

private theorem pushedFace (n shift : Zeta8) (k l : ℕ) (hk : k < l) (hl : l < 4)
    (ε : ℝ)
    (h0 : strictWindow (Real.sqrt 2 / 2) (hiddenX n shift + 2 * ε / 10000)
      (hiddenY n shift + ε / 10000))
    (h1 : strictWindow (Real.sqrt 2 / 2) (hiddenX (n + step k) shift + 2 * ε / 10000)
      (hiddenY (n + step k) shift + ε / 10000))
    (h2 : strictWindow (Real.sqrt 2 / 2) (hiddenX (n + step l) shift + 2 * ε / 10000)
      (hiddenY (n + step l) shift + ε / 10000))
    (h3 : strictWindow (Real.sqrt 2 / 2) (hiddenX (n + step k + step l) shift + 2 * ε / 10000)
      (hiddenY (n + step k + step l) shift + ε / 10000)) :
    faceDomain (Real.sqrt 2 / 2) k l (hiddenX n shift + 2 * ε / 10000)
      (hiddenY n shift + ε / 10000) := by
  have hk4 : k < 4 := by omega
  have hkstep := hidden_add_step n shift k hk4
  have hlstep := hidden_add_step n shift l hl
  have hklstep := hidden_add_step (n + step k) shift l hl
  rw [hkstep.1, hkstep.2] at h1 hklstep
  rw [hlstep.1, hlstep.2] at h2
  rw [hklstep.1, hklstep.2] at h3
  apply (four_strictWindow_iff_domain k l hk hl _ _).mp
  refine ⟨h0, ?_, ?_, ?_⟩
  · simpa only [add_assoc, add_comm, add_left_comm] using h1
  · simpa only [add_assoc, add_comm, add_left_comm] using h2
  · simpa only [add_assoc, add_comm, add_left_comm] using h3

/-- For every exact shift, including singular shifts resolved by the executable
tie-break, accepted faces sharing a page-interior point are identical. -/
theorem accepted_faces_interior_unique_all (n p shift : Zeta8) (k l r s : ℕ)
    (hk : k < l) (hl : l < 4) (hr : r < s) (hs : s < 4)
    (hf : faceAccepted n shift k l = true)
    (hg : faceAccepted p shift r s = true)
    (x y : ℝ) (hi : pageFaceInterior n k l x y) (hj : pageFaceInterior p r s x y) :
    n = p ∧ k = r ∧ l = s := by
  let points := [n, n + step k, n + step l, n + step k + step l,
    p, p + step r, p + step s, p + step r + step s]
  obtain ⟨δ, hδ, hstable⟩ := acceptedTieBreak_stable points shift
  let ε := δ / 2
  have he : 0 < ε := by dsimp [ε]; linarith
  have hed : ε < δ := by dsimp [ε]; linarith
  have hwindow : ∀ q ∈ points, accepted q shift = true →
      strictWindow (Real.sqrt 2 / 2) (hiddenX q shift + 2 * ε / 10000)
        (hiddenY q shift + ε / 10000) := by
    intro q hq h
    exact (pushedWindow q shift ε).mp ((hstable ε he hed q hq).mp h)
  simp only [faceAccepted, Bool.and_eq_true] at hf hg
  obtain ⟨⟨⟨hf0, hf1⟩, hf2⟩, hf3⟩ := hf
  obtain ⟨⟨⟨hg0, hg1⟩, hg2⟩, hg3⟩ := hg
  have hfn := pushedFace n shift k l hk hl ε
    (hwindow n (by simp [points]) hf0)
    (hwindow (n + step k) (by simp [points]) hf1)
    (hwindow (n + step l) (by simp [points]) hf2)
    (hwindow (n + step k + step l) (by simp [points]) hf3)
  have hfp := pushedFace p shift r s hr hs ε
    (hwindow p (by simp [points]) hg0)
    (hwindow (p + step r) (by simp [points]) hg1)
    (hwindow (p + step s) (by simp [points]) hg2)
    (hwindow (p + step r + step s) (by simp [points]) hg3)
  exact faceDomains_interior_unique n p shift (2 * ε / 10000) (ε / 10000)
    k l r s hk hl hr hs hfn hfp x y hi hj

/-- Two tiles emitted by a successful bounded generation cannot share a
page-interior point unless they are the same tile. -/
theorem generated_faces_interior_unique (query : Query) (shift : Zeta8)
    (maxCandidates maxTiles : ℕ) (result : Array AmmannBeenker.Tile)
    (h : generateBox query shift maxCandidates maxTiles = some result)
    (t u : AmmannBeenker.Tile) (ht : t ∈ result) (hu : u ∈ result)
    (x y : ℝ) (hi : pageFaceInterior t.base t.k t.l x y)
    (hj : pageFaceInterior u.base u.k u.l x y) : t = u := by
  have ht' := (mem_generateBox_iff query shift maxCandidates maxTiles result h t).mp ht
  have hu' := (mem_generateBox_iff query shift maxCandidates maxTiles result h u).mp hu
  have he := accepted_faces_interior_unique_all t.base u.base shift t.k t.l u.k u.l
    t.ordered t.upper u.ordered u.upper ht'.2.2.2.2 hu'.2.2.2.2 x y hi hj
  cases t
  cases u
  simp_all

end Tessella.Exact.AmmannBeenkerWindow
