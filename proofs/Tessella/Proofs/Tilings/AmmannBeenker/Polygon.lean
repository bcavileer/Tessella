module

public import Tessella.Proofs.Tilings.AmmannBeenker.Cover
public import Tessella.Proofs.Core.Algebra.Zeta8
public import Tessella.Proofs.Core.Geometry.Polygon

/-! Exact renderer polygons for Ammann–Beenker cut-and-project faces. -/

public section

namespace Tessella.Exact.AmmannBeenkerWindow

open Set
open scoped BigOperators

theorem zeta8_complex_value :
    Zeta8.ζ₈ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) +
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  have he : Zeta8.ζ₈ =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [Zeta8.ζ₈]
    congr 1
    push_cast
    ring
  rw [he, Complex.exp_mul_I]
  change Complex.cos (((Real.pi / 4 : ℝ) : ℂ)) +
      Complex.sin (((Real.pi / 4 : ℝ) : ℂ)) * Complex.I = _
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]

theorem zeta8_toRealProd (n : Zeta8) :
    Complex.equivRealProd (Zeta8.toComplex n) =
      ((n.c0 : ℝ) + (Real.sqrt 2 / 2) * n.c1 - (Real.sqrt 2 / 2) * n.c3,
        (Real.sqrt 2 / 2) * n.c1 + n.c2 + (Real.sqrt 2 / 2) * n.c3) := by
  have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := congrArg (fun r : ℝ => r * (n.c0 : ℝ)) hs
  have h1 := congrArg (fun r : ℝ => r * (n.c1 : ℝ)) hs
  have h2 := congrArg (fun r : ℝ => r * (n.c2 : ℝ)) hs
  have h3 := congrArg (fun r : ℝ => r * (n.c3 : ℝ)) hs
  have h3s := congrArg (fun r : ℝ => r * Real.sqrt 2 * (n.c3 : ℝ)) hs
  apply Prod.ext
  all_goals
    simp [Complex.equivRealProd, Zeta8.toComplex, zeta8_complex_value,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      pow_succ]
    nlinarith

theorem zeta8_pow_eq_step (k : ℕ) (hk : k < 4) :
    Zeta8.pow Zeta8.zeta k = step k := by
  interval_cases k <;> rfl

@[expose] def unitSquare : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

@[expose] def unitSquareVertices : Set (ℝ × ℝ) :=
  {(0, 0), (1, 0), (1, 1), (0, 1)}

theorem unitSquare_eq_convexHull :
    unitSquare = convexHull ℝ unitSquareVertices := by
  apply Set.Subset.antisymm
  · intro p hp
    rcases p with ⟨a, b⟩
    have ha : 0 ≤ a ∧ a ≤ 1 := hp.1
    have hb : 0 ≤ b ∧ b ≤ 1 := hp.2
    let weights : Fin 4 → ℝ := ![(1 - a) * (1 - b), a * (1 - b), a * b, (1 - a) * b]
    let vertices : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1)]
    have hw : ∀ i, 0 ≤ weights i := by
      intro i
      fin_cases i
      · exact mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
      · exact mul_nonneg ha.1 (sub_nonneg.mpr hb.2)
      · exact mul_nonneg ha.1 hb.1
      · exact mul_nonneg (sub_nonneg.mpr ha.2) hb.1
    have hsum : ∑ i, weights i = 1 := by
      simp [weights, Fin.sum_univ_succ]
      ring
    have hv : ∀ i, vertices i ∈ unitSquareVertices := by
      intro i
      fin_cases i <;> simp [vertices, unitSquareVertices]
    have hp : ∑ i, weights i • vertices i = (a, b) := by
      apply Prod.ext <;> simp [weights, vertices, Fin.sum_univ_succ] <;> ring
    exact mem_convexHull_of_exists_fintype weights vertices hw hsum hv hp
  · apply convexHull_min
    · intro p hp
      simp [unitSquareVertices] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num [unitSquare]
    · exact (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)

@[expose] def faceLinear (e f : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun := fun q => (q.1 * e.1 + q.2 * f.1, q.1 * e.2 + q.2 * f.2)
  map_add' := by
    intro a b
    apply Prod.ext <;> simp <;> ring
  map_smul' := by
    intro r a
    apply Prod.ext <;> simp <;> ring

@[expose] noncomputable def faceHomeomorph (p e f : ℝ × ℝ)
    (hdet : e.1 * f.2 - e.2 * f.1 ≠ 0) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := fun q => p + faceLinear e f q
  invFun := fun q =>
    (((q.1 - p.1) * f.2 - (q.2 - p.2) * f.1) / (e.1 * f.2 - e.2 * f.1),
      (e.1 * (q.2 - p.2) - e.2 * (q.1 - p.1)) / (e.1 * f.2 - e.2 * f.1))
  left_inv := by
    intro q
    have hdet' : e.1 * f.2 - f.1 * e.2 ≠ 0 := by convert hdet using 1; ring
    have hdet'' : f.2 * e.1 - f.1 * e.2 ≠ 0 := by convert hdet using 1; ring
    apply Prod.ext <;> dsimp [faceLinear]
    all_goals (field_simp [hdet, hdet', hdet'']; ring)
  right_inv := by
    intro q
    have hdet' : e.1 * f.2 - f.1 * e.2 ≠ 0 := by convert hdet using 1; ring
    have hdet'' : f.2 * e.1 - f.1 * e.2 ≠ 0 := by convert hdet using 1; ring
    apply Prod.ext <;> dsimp [faceLinear]
    all_goals (field_simp [hdet, hdet', hdet'']; ring)
  continuous_toFun := by
    dsimp [faceLinear]
    fun_prop
  continuous_invFun := by fun_prop

theorem faceHomeomorph_image_square (p e f : ℝ × ℝ)
    (hdet : e.1 * f.2 - e.2 * f.1 ≠ 0) :
    faceHomeomorph p e f hdet '' unitSquare =
      convexHull ℝ (faceHomeomorph p e f hdet '' unitSquareVertices) := by
  let T : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    (AffineEquiv.constVAdd ℝ (ℝ × ℝ) p).toAffineMap.comp (faceLinear e f).toAffineMap
  have h := T.image_convexHull unitSquareVertices
  rw [unitSquare_eq_convexHull]
  simpa [T, faceHomeomorph] using h

private noncomputable def pageBase (n : Zeta8) : ℝ × ℝ :=
  ((n.c0 : ℝ) + (Real.sqrt 2 / 2) * n.c1 - (Real.sqrt 2 / 2) * n.c3,
    (Real.sqrt 2 / 2) * n.c1 + n.c2 + (Real.sqrt 2 / 2) * n.c3)

private def tileFirst (tile : AmmannBeenker.Tile) : Fin 4 :=
  ⟨tile.k, by have := tile.ordered; have := tile.upper; omega⟩

private def tileSecond (tile : AmmannBeenker.Tile) : Fin 4 :=
  ⟨tile.l, tile.upper⟩

private theorem tileDirections_det_ne (tile : AmmannBeenker.Tile) :
    (pageDirection (tileFirst tile)).1 * (pageDirection (tileSecond tile)).2 -
      (pageDirection (tileFirst tile)).2 * (pageDirection (tileSecond tile)).1 ≠ 0 := by
  have hne : tileSecond tile ≠ tileFirst tile := by
    intro he
    have hv := congrArg Fin.val he
    dsimp [tileFirst, tileSecond] at hv
    have := tile.ordered
    omega
  have h := gridLineTangent_dot_ne (tileFirst tile) (tileSecond tile) hne
  simp only [gridDot, gridLineTangent] at h
  intro he
  apply h
  linarith

private noncomputable def tileHomeomorph (tile : AmmannBeenker.Tile) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  faceHomeomorph (pageBase tile.base) (pageDirection (tileFirst tile))
    (pageDirection (tileSecond tile)) (tileDirections_det_ne tile)

/-- The page projections of the exact vertices emitted by the renderer. -/
noncomputable def tileVertexSet (tile : AmmannBeenker.Tile) : Set (ℝ × ℝ) :=
  {p | ∃ v ∈ tile.vertices, Complex.equivRealProd (Zeta8.toComplex v) = p}

/-- The convex polygon of an exact renderer tile. -/
noncomputable def tilePolygon (tile : AmmannBeenker.Tile) : Set (ℝ × ℝ) :=
  convexHull ℝ (tileVertexSet tile)

private theorem pageBase_add_step (n : Zeta8) (k : ℕ) (hk : k < 4) :
    pageBase (n + step k) = pageBase n + pageDirection ⟨k, hk⟩ := by
  change pageBase (Zeta8.add n (step k)) = _
  interval_cases k <;>
    simp [pageBase, pageDirection, step, Zeta8.add]
  all_goals try constructor
  all_goals ring

private theorem tileVertexSet_eq_image (tile : AmmannBeenker.Tile) :
    tileVertexSet tile = tileHomeomorph tile '' unitSquareVertices := by
  have hk : tile.k < 4 := by have := tile.ordered; have := tile.upper; omega
  have hp0 : Complex.equivRealProd (Zeta8.toComplex tile.base) = pageBase tile.base :=
    zeta8_toRealProd tile.base
  have hp1 : Complex.equivRealProd (Zeta8.toComplex (tile.base + step tile.k)) =
      pageBase tile.base + pageDirection (tileFirst tile) := by
    rw [zeta8_toRealProd]
    exact pageBase_add_step tile.base tile.k hk
  have hp3 : Complex.equivRealProd (Zeta8.toComplex (tile.base + step tile.l)) =
      pageBase tile.base + pageDirection (tileSecond tile) := by
    rw [zeta8_toRealProd]
    exact pageBase_add_step tile.base tile.l tile.upper
  have hp2 : Complex.equivRealProd
      (Zeta8.toComplex (tile.base + step tile.k + step tile.l)) =
      (pageBase tile.base + pageDirection (tileFirst tile)) +
        pageDirection (tileSecond tile) := by
    rw [zeta8_toRealProd]
    change pageBase (tile.base + step tile.k + step tile.l) = _
    rw [pageBase_add_step _ _ tile.upper, pageBase_add_step _ _ hk]
    rfl
  have hp2' : Complex.equivRealProd
      (Zeta8.toComplex (tile.base + (step tile.k + step tile.l))) =
      pageBase tile.base + (pageDirection (tileFirst tile) + pageDirection (tileSecond tile)) := by
    simpa only [add_assoc] using hp2
  have hadd :
      ((pageDirection (tileFirst tile)).1 + (pageDirection (tileSecond tile)).1,
        (pageDirection (tileFirst tile)).2 + (pageDirection (tileSecond tile)).2) =
        pageDirection (tileFirst tile) + pageDirection (tileSecond tile) := rfl
  ext p
  simp [tileVertexSet, AmmannBeenker.Tile.vertices, Zeta8.ammannTile,
    zeta8_pow_eq_step _ hk, zeta8_pow_eq_step _ tile.upper, hp0, hp1, hp2', hp3,
    tileHomeomorph, faceHomeomorph, faceLinear, unitSquareVertices,
    -Complex.equivRealProd_apply, hadd, show ((0, 0) : ℝ × ℝ) = 0 from rfl, add_assoc,
    eq_comm]

private theorem tilePolygon_eq_image (tile : AmmannBeenker.Tile) :
    tilePolygon tile = tileHomeomorph tile '' unitSquare := by
  rw [tilePolygon, tileVertexSet_eq_image]
  exact (faceHomeomorph_image_square _ _ _ _).symm

private theorem page_coefficients (j k : Fin 4) (hjk : j ≠ k) (a : Fin 4 → ℝ)
    (hzero : ∀ i, i ≠ j → i ≠ k → a i = 0) :
    a 0 + (Real.sqrt 2 / 2) * a 1 - (Real.sqrt 2 / 2) * a 3 =
        a j * (pageDirection j).1 + a k * (pageDirection k).1 ∧
      (Real.sqrt 2 / 2) * a 1 + a 2 + (Real.sqrt 2 / 2) * a 3 =
        a j * (pageDirection j).2 + a k * (pageDirection k).2 := by
  have h0 := hzero 0
  have h1 := hzero 1
  have h2 := hzero 2
  have h3 := hzero 3
  fin_cases j <;> fin_cases k <;> try { contradiction }
  all_goals
    norm_num at h0 h1 h2 h3
  all_goals
    simp_all [pageDirection]
  all_goals try constructor
  all_goals ring

private def faceCoordinates (tile : AmmannBeenker.Tile) (P : ℝ → Prop)
    (p : ℝ × ℝ) : Prop :=
  ∃ a : Fin 4 → ℝ,
    (∀ i, if i.val = tile.k ∨ i.val = tile.l then P (a i) else a i = 0) ∧
    p.1 = (tile.base.c0 : ℝ) + a 0 +
      (Real.sqrt 2 / 2) * ((tile.base.c1 : ℝ) + a 1) -
        (Real.sqrt 2 / 2) * ((tile.base.c3 : ℝ) + a 3) ∧
    p.2 = (Real.sqrt 2 / 2) * ((tile.base.c1 : ℝ) + a 1) +
      (tile.base.c2 : ℝ) + a 2 +
        (Real.sqrt 2 / 2) * ((tile.base.c3 : ℝ) + a 3)

private theorem faceCoordinates_iff_image (tile : AmmannBeenker.Tile) (P : ℝ → Prop)
    (p : ℝ × ℝ) :
    faceCoordinates tile P p ↔
      p ∈ tileHomeomorph tile '' {q | P q.1 ∧ P q.2} := by
  classical
  let j := tileFirst tile
  let k := tileSecond tile
  have hjk : j ≠ k := by
    intro he
    have hv := congrArg Fin.val he
    dsimp [j, k, tileFirst, tileSecond] at hv
    have := tile.ordered
    omega
  have hequiv (i : Fin 4) :
      (i.val = tile.k ∨ i.val = tile.l) ↔ (i = j ∨ i = k) := by
    constructor
    · rintro (h | h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    · rintro (rfl | rfl) <;> simp [j, k, tileFirst, tileSecond]
  constructor
  · rintro ⟨a, ha, hx, hy⟩
    have haj : P (a j) := by
      have h := ha j
      simpa only [ite_eq_left ((hequiv j).mpr (Or.inl rfl))] using h
    have hak : P (a k) := by
      have h := ha k
      simpa only [ite_eq_left ((hequiv k).mpr (Or.inr rfl))] using h
    have hz : ∀ i, i ≠ j → i ≠ k → a i = 0 := by
      intro i hij hik
      have hn : ¬ (i.val = tile.k ∨ i.val = tile.l) :=
        fun h => ((hequiv i).mp h).elim hij hik
      simpa only [ite_eq_right hn] using ha i
    have hc := page_coefficients j k hjk a hz
    dsimp [j, k] at hc
    refine ⟨(a j, a k), ⟨haj, hak⟩, ?_⟩
    apply Prod.ext <;>
      simp [tileHomeomorph, faceHomeomorph, faceLinear, pageBase, j, k] <;>
      nlinarith [hc.1, hc.2, hx, hy]
  · rintro ⟨q, hq, hp⟩
    let a : Fin 4 → ℝ := fun i => if i = j then q.1 else if i = k then q.2 else 0
    have haj : a j = q.1 := by simp [a]
    have hak : a k = q.2 := by simp [a, Ne.symm hjk]
    have hz : ∀ i, i ≠ j → i ≠ k → a i = 0 := by
      intro i hij hik
      simp [a, hij, hik]
    have hc := page_coefficients j k hjk a hz
    rw [haj, hak] at hc
    dsimp [j, k] at hc
    refine ⟨a, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = j
      · subst i
        simp only [ite_eq_left ((hequiv j).mpr (Or.inl rfl)), haj]
        exact hq.1
      · by_cases hi' : i = k
        · subst i
          simp only [ite_eq_left ((hequiv k).mpr (Or.inr rfl)), hak]
          exact hq.2
        · have hn : ¬ (i.val = tile.k ∨ i.val = tile.l) :=
            fun h => ((hequiv i).mp h).elim hi hi'
          simp only [ite_eq_right hn]
          exact hz i hi hi'
    · have hp1 := congrArg Prod.fst hp
      simp [tileHomeomorph, faceHomeomorph, faceLinear, pageBase] at hp1
      nlinarith [hc.1]
    · have hp2 := congrArg Prod.snd hp
      simp [tileHomeomorph, faceHomeomorph, faceLinear, pageBase] at hp2
      nlinarith [hc.2]

/-- The renderer polygon is exactly the closed page-face parallelogram. -/
theorem tilePolygon_eq_pageFaceClosure (tile : AmmannBeenker.Tile) :
    tilePolygon tile = {p | pageFaceClosure tile.base tile.k tile.l p.1 p.2} := by
  ext p
  rw [tilePolygon_eq_image]
  have h := faceCoordinates_iff_image tile (fun a => 0 ≤ a ∧ a ≤ 1) p
  simpa [faceCoordinates, pageFaceClosure, unitSquare, and_assoc, and_left_comm, and_comm] using h.symm

/-- The topological polygon interior is the strict page-face parallelogram. -/
theorem interior_tilePolygon_eq_pageFaceInterior (tile : AmmannBeenker.Tile) :
    interior (tilePolygon tile) =
      {p | pageFaceInterior tile.base tile.k tile.l p.1 p.2} := by
  rw [tilePolygon_eq_image, ← (tileHomeomorph tile).image_interior]
  have hinterior : interior unitSquare = {q : ℝ × ℝ |
      (0 < q.1 ∧ q.1 < 1) ∧ (0 < q.2 ∧ q.2 < 1)} := by
    change interior (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = _
    rw [interior_prod_eq]
    ext ⟨a, b⟩
    simp
  rw [hinterior]
  ext p
  have h := faceCoordinates_iff_image tile (fun a => 0 < a ∧ a < 1) p
  simpa [faceCoordinates, pageFaceInterior, pageFaceCoordinates] using h.symm

/-- The family of all accepted exact faces at a fixed shift. -/
abbrev AcceptedFace (shift : Zeta8) :=
  { tile : AmmannBeenker.Tile // faceAccepted tile.base shift tile.k tile.l = true }

/-- Accepted renderer polygons cover the plane and have disjoint interiors. -/
theorem accepted_faces_polygons_tile_plane (shift : Zeta8) :
    PeriodicSpec.CoversSpace (fun f : AcceptedFace shift => tilePolygon f.val) ∧
      PeriodicSpec.InteriorsPairwiseDisjointIn
        (fun f : AcceptedFace shift => tilePolygon f.val) := by
  constructor
  · intro p
    obtain ⟨tile, ha, hp⟩ := accepted_faces_cover_plane shift p.1 p.2
    refine ⟨⟨tile, ha⟩, ?_⟩
    change p ∈ tilePolygon tile
    rw [tilePolygon_eq_pageFaceClosure]
    exact hp
  · intro f g hne
    apply Set.disjoint_left.mpr
    intro p hf hg
    rw [interior_tilePolygon_eq_pageFaceInterior] at hf hg
    have hs := accepted_faces_interior_unique_all f.val.base g.val.base
      shift f.val.k f.val.l g.val.k g.val.l f.val.ordered f.val.upper
      g.val.ordered g.val.upper f.property g.property p.1 p.2 hf hg
    apply hne
    apply Subtype.ext
    cases f with
    | mk ft fh =>
      cases g with
      | mk gt gh =>
        cases ft
        cases gt
        simp_all

/-- Polygons emitted by a bounded generation have pairwise-disjoint interiors. -/
theorem generated_polygons_interiors_disjoint (query : Query) (shift : Zeta8)
    (maxCandidates maxTiles : ℕ) (result : Array AmmannBeenker.Tile)
    (h : generateBox query shift maxCandidates maxTiles = some result) :
    ∀ t ∈ result, ∀ u ∈ result, t ≠ u →
      Disjoint (interior (tilePolygon t)) (interior (tilePolygon u)) := by
  intro t ht u hu hne
  apply Set.disjoint_left.mpr
  intro p hp hq
  rw [interior_tilePolygon_eq_pageFaceInterior] at hp hq
  exact hne (generated_faces_interior_unique query shift maxCandidates maxTiles result h
    t u ht hu p.1 p.2 hp hq)

end Tessella.Exact.AmmannBeenkerWindow
