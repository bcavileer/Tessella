module

public import Tessella.Proofs.Tilings.Penrose.CutAndProject.Geometry
public import Tessella.Proofs.Tilings.Penrose.CutAndProject.Cover
public import Tessella.Proofs.Tilings.AmmannBeenker.Polygon

/-! Geometry of the actual exact rhombus vertex lists. -/

public section

namespace Tessella.Exact.PenroseWindow

open scoped BigOperators
open Set
open AmmannBeenkerWindow (unitSquare unitSquareVertices faceLinear faceHomeomorph
  faceHomeomorph_image_square)

@[expose] noncomputable def tileVertex (t : Tile) (i : Fin 4) : ℂ :=
  Zeta10.toComplex (t.vertices[i.val]!)

@[expose] noncomputable def signedDoubleArea (t : Tile) : ℝ :=
  ∑ i : Fin 4,
    let j : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    (tileVertex t i).re * (tileVertex t j).im -
      (tileVertex t i).im * (tileVertex t j).re

theorem tile_unit_edges (t : Tile) (i : Fin 4) :
    Complex.normSq (tileVertex t ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ -
      tileVertex t i) = 1 := by
  have he := pageStep_normSq t.k
  have hf := pageStep_normSq t.l
  unfold tileVertex Tile.vertices
  split <;> fin_cases i
  all_goals norm_num [Zeta10.toComplex_add]
  all_goals ring_nf
  all_goals first
    | simpa [Complex.normSq_neg, Complex.normSq_mul] using he
    | simpa [Complex.normSq_neg, Complex.normSq_mul] using hf

theorem signedDoubleArea_eq (t : Tile) :
    signedDoubleArea t =
      if 2 * (t.l.val - t.k.val) < 5 then
        2 * ((pageDirection t.k).1 * (pageDirection t.l).2 -
          (pageDirection t.k).2 * (pageDirection t.l).1)
      else
        -2 * ((pageDirection t.k).1 * (pageDirection t.l).2 -
          (pageDirection t.k).2 * (pageDirection t.l).1) := by
  have hk := pageStep_toRealProd t.k
  have hl := pageStep_toRealProd t.l
  have hxk := congrArg Prod.fst hk
  have hyk := congrArg Prod.snd hk
  have hxl := congrArg Prod.fst hl
  have hyl := congrArg Prod.snd hl
  change (Zeta10.toComplex (pageStep t.k)).re = _ at hxk
  change (Zeta10.toComplex (pageStep t.k)).im = _ at hyk
  change (Zeta10.toComplex (pageStep t.l)).re = _ at hxl
  change (Zeta10.toComplex (pageStep t.l)).im = _ at hyl
  unfold signedDoubleArea tileVertex Tile.vertices
  split
  all_goals
    simp [Fin.sum_univ_succ, Zeta10.toComplex_add, hxk, hyk, hxl, hyl]
    ring

theorem tile_signed_area_pos (t : Tile) : 0 < signedDoubleArea t := by
  rw [signedDoubleArea_eq]
  have hp := sine72_pos
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hss := congrArg (fun x : ℝ => sine72 * x) hs
  have hn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hg : 0 < Real.sqrt 5 - 1 := by nlinarith
  have hm := mul_pos hp hg
  obtain ⟨base, k, l, hkl⟩ := t
  simp only [Fin.lt_def] at hkl
  fin_cases k <;> fin_cases l
  all_goals norm_num at hkl
  all_goals norm_num [pageDirection, directionX, directionY]
  all_goals nlinarith

theorem pageDirection_dot (k l : Fin 5) (hkl : k < l) :
    (pageDirection k).1 * (pageDirection l).1 +
        (pageDirection k).2 * (pageDirection l).2 =
      if l.val - k.val = 1 ∨ l.val - k.val = 4 then
        (Real.sqrt 5 - 1) / 4 else -(Real.sqrt 5 + 1) / 4 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [Fin.lt_def] at hkl
  fin_cases k <;> fin_cases l
  all_goals norm_num at hkl
  all_goals norm_num [pageDirection, directionX, directionY]
  all_goals ring_nf
  all_goals simp only [sine72_sq, hs]
  all_goals ring_nf
  all_goals simp only [hs]
  all_goals ring

/-- Adjacent fifth-root directions give thick rhombi; the other pairs give thin rhombi. -/
theorem tile_acute_dot (t : Tile) :
    |(pageDirection t.k).1 * (pageDirection t.l).1 +
        (pageDirection t.k).2 * (pageDirection t.l).2| =
      if t.l.val - t.k.val = 1 ∨ t.l.val - t.k.val = 4 then
        (Real.sqrt 5 - 1) / 4 else (Real.sqrt 5 + 1) / 4 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5 : 0 < Real.sqrt 5 - 1 := by nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  rw [pageDirection_dot _ _ t.ordered]
  split_ifs
  · exact abs_of_pos (by positivity)
  · rw [neg_div, abs_neg]
    exact abs_of_pos (by positivity)

theorem tile_acute_dot_eq_cos (t : Tile) :
    |(pageDirection t.k).1 * (pageDirection t.l).1 +
        (pageDirection t.k).2 * (pageDirection t.l).2| =
      if t.l.val - t.k.val = 1 ∨ t.l.val - t.k.val = 4 then
        Real.cos (2 * Real.pi / 5) else Real.cos (Real.pi / 5) := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring,
      Real.cos_two_mul, Real.cos_pi_div_five]
    nlinarith
  rw [tile_acute_dot, hc, Real.cos_pi_div_five]
  simp [add_comm]

theorem project_toRealProd (n : Grid5) :
    Complex.equivRealProd (Zeta10.toComplex (project n)) =
      pagePoint (fun j => (n j : ℝ)) := by
  have h (j : Fin 5) := pageStep_toRealProd j
  have hx (j : Fin 5) : (Zeta10.toComplex (pageStep j)).re = (pageDirection j).1 :=
    congrArg Prod.fst (h j)
  have hy (j : Fin 5) : (Zeta10.toComplex (pageStep j)).im = (pageDirection j).2 :=
    congrArg Prod.snd (h j)
  apply Prod.ext
  all_goals
    simp [project, List.finRange, Zeta10.toComplex_add, Zeta10.toComplex_scale,
      Complex.equivRealProd, pagePoint, Fin.sum_univ_succ, hx, hy]
    ring

noncomputable def tileVertexSet (t : Tile) : Set (ℝ × ℝ) :=
  {p | ∃ v ∈ t.vertices, Complex.equivRealProd (Zeta10.toComplex v) = p}

noncomputable def tilePolygon (t : Tile) : Set (ℝ × ℝ) :=
  convexHull ℝ (tileVertexSet t)

@[expose] noncomputable def tileHomeomorph (t : Tile) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  faceHomeomorph (pagePoint (fun j => (t.base j : ℝ)))
    (pageDirection t.k) (pageDirection t.l)
    (by simpa only [mul_comm] using pageDirection_det_ne_zero t.k t.l (ne_of_lt t.ordered))

theorem tileVertexSet_eq_image (t : Tile) :
    tileVertexSet t = tileHomeomorph t '' unitSquareVertices := by
  have hp := project_toRealProd t.base
  have he := pageStep_toRealProd t.k
  have hf := pageStep_toRealProd t.l
  have hx := congrArg Prod.fst hp
  have hy := congrArg Prod.snd hp
  have hex := congrArg Prod.fst he
  have hey := congrArg Prod.snd he
  have hfx := congrArg Prod.fst hf
  have hfy := congrArg Prod.snd hf
  change (Zeta10.toComplex (project t.base)).re = _ at hx
  change (Zeta10.toComplex (project t.base)).im = _ at hy
  change (Zeta10.toComplex (pageStep t.k)).re = _ at hex
  change (Zeta10.toComplex (pageStep t.k)).im = _ at hey
  change (Zeta10.toComplex (pageStep t.l)).re = _ at hfx
  change (Zeta10.toComplex (pageStep t.l)).im = _ at hfy
  ext p
  unfold tileVertexSet Tile.vertices
  split
  all_goals
    simp [tileHomeomorph, faceHomeomorph, faceLinear, unitSquareVertices,
      Zeta10.toComplex_add, Complex.equivRealProd, hx, hy, hex, hey, hfx, hfy,
      Prod.ext_iff, Prod.add_def, eq_comm, add_assoc]
  tauto

theorem tilePolygon_eq_image (t : Tile) :
    tilePolygon t = tileHomeomorph t '' unitSquare := by
  rw [tilePolygon, tileVertexSet_eq_image]
  exact (faceHomeomorph_image_square _ _ _ _).symm

theorem tilePolygon_eq_pageFaceClosure (t : Tile) :
    tilePolygon t = {p | pageFaceClosure t.base t.k t.l p} := by
  rw [tilePolygon_eq_image]
  ext p
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, hp⟩
    refine ⟨a, b, ha0, ha1, hb0, hb1, ?_⟩
    simpa [tileHomeomorph, faceHomeomorph, faceLinear, Prod.add_def, add_assoc]
      using hp.symm
  · rintro ⟨a, b, ha0, ha1, hb0, hb1, hp⟩
    refine ⟨(a, b), ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, ?_⟩
    simpa [tileHomeomorph, faceHomeomorph, faceLinear, Prod.add_def, add_assoc]
      using hp.symm

theorem pageFaceInterior_iff (n : Grid5) (k l : Fin 5) (hkl : k ≠ l) (p : ℝ × ℝ) :
    pageFaceInterior n k l p ↔
      ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
        p = ((pagePoint (fun j => (n j : ℝ))).1 +
            a * (pageDirection k).1 + b * (pageDirection l).1,
          (pagePoint (fun j => (n j : ℝ))).2 +
            a * (pageDirection k).2 + b * (pageDirection l).2) := by
  have hsum (a : Fin 5 → ℝ) (ha : pageFaceCoordinates k l a) :
      pagePoint a =
        (a k * (pageDirection k).1 + a l * (pageDirection l).1,
          a k * (pageDirection k).2 + a l * (pageDirection l).2) := by
    have hzero (j : Fin 5) (hjk : j ≠ k) (hjl : j ≠ l) : a j = 0 := by
      have h := ha j
      simpa [hjk, hjl] using h
    have hs (f : Fin 5 → ℝ) :
        (∑ j, a j * f j) = a k * f k + a l * f l := by
      have h := Finset.sum_subset (f := fun j => a j * f j)
        (show ({k, l} : Finset (Fin 5)) ⊆ Finset.univ by simp)
        (fun j _ hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          rw [hzero j hj.1 hj.2, zero_mul])
      rw [← h]
      simp [hkl]
    apply Prod.ext
    · exact hs (fun j => (pageDirection j).1)
    · exact hs (fun j => (pageDirection j).2)
  constructor
  · rintro ⟨a, ha, hp⟩
    have hk := ha k
    have hl := ha l
    simp only [true_or, or_true, ↓reduceIte] at hk hl
    refine ⟨a k, a l, hk.1, hk.2, hl.1, hl.2, ?_⟩
    have hs := hsum a ha
    rw [← hp]
    apply Prod.ext
    · have hx := congrArg Prod.fst hs
      simp only [pagePoint, add_mul, Finset.sum_add_distrib] at hx ⊢
      linarith
    · have hy := congrArg Prod.snd hs
      simp only [pagePoint, add_mul, Finset.sum_add_distrib] at hy ⊢
      linarith
  · rintro ⟨a, b, ha0, ha1, hb0, hb1, hp⟩
    let c : Fin 5 → ℝ := fun j => if j = k then a else if j = l then b else 0
    have hc : pageFaceCoordinates k l c := by
      intro j
      by_cases hjk : j = k
      · simp [hjk, c, ha0, ha1]
      by_cases hjl : j = l
      · simp [hjl, c, Ne.symm hkl, hb0, hb1]
      · simp [hjk, hjl, c]
    refine ⟨c, hc, ?_⟩
    have hs := hsum c hc
    simp [c, Ne.symm hkl] at hs
    rw [hp]
    apply Prod.ext
    · have hx := congrArg Prod.fst hs
      simp only [pagePoint, add_mul, Finset.sum_add_distrib] at hx ⊢
      linarith
    · have hy := congrArg Prod.snd hs
      simp only [pagePoint, add_mul, Finset.sum_add_distrib] at hy ⊢
      linarith

theorem interior_tilePolygon_eq_pageFaceInterior (t : Tile) :
    interior (tilePolygon t) = {p | pageFaceInterior t.base t.k t.l p} := by
  rw [tilePolygon_eq_image, ← (tileHomeomorph t).image_interior]
  have hi : interior unitSquare =
      Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    unfold unitSquare
    rw [interior_prod_eq]
    simp
  rw [hi]
  ext p
  change p ∈ tileHomeomorph t '' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ↔
    pageFaceInterior t.base t.k t.l p
  rw [pageFaceInterior_iff _ _ _ (ne_of_lt t.ordered)]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, hp⟩
    refine ⟨a, b, ha0, ha1, hb0, hb1, ?_⟩
    simpa [tileHomeomorph, faceHomeomorph, faceLinear, Prod.add_def, add_assoc]
      using hp.symm
  · rintro ⟨a, b, ha0, ha1, hb0, hb1, hp⟩
    refine ⟨(a, b), ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, ?_⟩
    simpa [tileHomeomorph, faceHomeomorph, faceLinear, Prod.add_def, add_assoc]
      using hp.symm

abbrev AcceptedFace (shift : Grid5) :=
  {tile : Tile // faceAccepted tile.base shift tile.k tile.l = true}

theorem accepted_faces_polygons_tile_plane (shift : Grid5) :
    PeriodicSpec.CoversSpace (fun f : AcceptedFace shift => tilePolygon f.val) ∧
      PeriodicSpec.InteriorsPairwiseDisjointIn
        (fun f : AcceptedFace shift => tilePolygon f.val) := by
  constructor
  · intro p
    obtain ⟨t, ha, hp⟩ := accepted_faces_cover_plane shift p
    refine ⟨⟨t, ha⟩, ?_⟩
    change p ∈ tilePolygon t
    rw [tilePolygon_eq_pageFaceClosure]
    exact hp
  · intro f g hne
    apply Set.disjoint_left.mpr
    intro p hf hg
    rw [interior_tilePolygon_eq_pageFaceInterior] at hf hg
    obtain ⟨hn, hk, hl⟩ := accepted_faces_interior_unique_all f.val.base g.val.base
      shift f.val.k f.val.l g.val.k g.val.l f.val.ordered g.val.ordered
      f.property g.property p hf hg
    apply hne
    apply Subtype.ext
    cases f with
    | mk ft fh =>
      cases g with
      | mk gt gh =>
        cases ft
        cases gt
        simp_all

theorem generated_polygons_interiors_disjoint (query : Query) (shift : Grid5)
    (maxCandidates maxTiles : ℕ) (result : Array Tile)
    (h : generateBox query shift maxCandidates maxTiles = some result) :
    ∀ t ∈ result, ∀ u ∈ result, t ≠ u →
      Disjoint (interior (tilePolygon t)) (interior (tilePolygon u)) := by
  intro t ht u hu hne
  apply Set.disjoint_left.mpr
  intro p hp hq
  rw [interior_tilePolygon_eq_pageFaceInterior] at hp hq
  exact hne (generated_faces_interior_unique query shift maxCandidates maxTiles result h
    t u ht hu p hp hq)

end Tessella.Exact.PenroseWindow
