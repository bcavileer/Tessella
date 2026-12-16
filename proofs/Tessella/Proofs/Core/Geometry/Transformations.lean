module

public import Tessella.Proofs.Core.Algebra.QuadraticInt
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Convex.Hull

/-!
# Transforming periodic edge matching

Mapping both endpoints of each edge preserves the existing distinct-index
partner relation. This alone does not establish coverage or non-overlap; an
arbitrary map can even collapse edges.
-/

public section

namespace Tessella.Exact.PeriodicSpec

/-- A family of exact plane regions covers the whole complex plane. -/
def CoversPlane {ι : Type*} (tiles : ι → Set ℂ) : Prop :=
  ∀ z, ∃ i, z ∈ tiles i

/-- Distinct regions in a family have disjoint interiors. -/
def InteriorsPairwiseDisjoint {ι : Type*} (tiles : ι → Set ℂ) : Prop :=
  ∀ i j, i ≠ j → Disjoint (interior (tiles i)) (interior (tiles j))

/-- Covers a topological space with a family of regions. -/
@[expose] def CoversSpace {X ι : Type*} (tiles : ι → Set X) : Prop :=
  ∀ x, ∃ i, x ∈ tiles i

/-- Distinct regions have pairwise-disjoint topological interiors. -/
@[expose] def InteriorsPairwiseDisjointIn {X ι : Type*} [TopologicalSpace X]
    (tiles : ι → Set X) : Prop :=
  ∀ i j, i ≠ j → Disjoint (interior (tiles i)) (interior (tiles j))

/-- Translate a region by a point in an additive topological space. -/
def translateRegion {V : Type*} [AddGroup V] (v : V) (region : Set V) : Set V :=
  (fun x => v + x) '' region

/-- Membership in a translated region is witnessed by a translated point. -/
theorem mem_translateRegion_iff {V : Type*} [AddGroup V]
    (v x : V) (region : Set V) :
    x ∈ translateRegion v region ↔ ∃ y ∈ region, v + y = x :=
  by
    change x ∈ (fun y => v + y) '' region ↔ _
    exact Set.mem_image (fun y => v + y) region x

/-- The family of all translates of a finite fundamental-cell partition. -/
@[expose] def latticeShift {V : Type*} [AddGroup V] (u v : V)
    (ij : ℤ × ℤ) : V :=
  ij.1 • u + ij.2 • v

/-- The family of all lattice translates of a finite fundamental-cell
partition. -/
@[expose] def fundamentalCellCopies {V ι : Type*} [AddGroup V]
    (u v : V) (tiles : ι → Set V) : (ℤ × ℤ) × ι → Set V :=
  fun ki => translateRegion (latticeShift u v ki.1) (tiles ki.2)

/-- Exchanging the lattice basis vectors reindexes the same family of copies. -/
theorem fundamentalCellCopies_swap {V ι : Type*} [AddCommGroup V]
    (u v : V) (tiles : ι → Set V) (ki : (ℤ × ℤ) × ι) :
    fundamentalCellCopies v u tiles ki =
      fundamentalCellCopies u v tiles (ki.1.swap, ki.2) := by
  simp [fundamentalCellCopies, latticeShift, add_comm]

private def translateHomeomorph {V : Type*} [AddGroup V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousNeg V] (v : V) : V ≃ₜ V where
  toFun := fun x => v + x
  invFun := fun x => -v + x
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  continuous_toFun := continuous_const.add continuous_id
  continuous_invFun := continuous_const.add continuous_id

private theorem interior_translateRegion {V : Type*} [AddGroup V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousNeg V] (v : V) (region : Set V) :
    interior (translateRegion v region) = translateRegion v (interior region) := by
  exact (translateHomeomorph v).image_interior region |>.symm

/-- Reverse a translated pair in an interior-disjointness statement. -/
theorem disjoint_interior_translateRegion_reverse
    {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousNeg V]
    (offset : V) (first second : Set V)
    (h : Disjoint (interior second)
      (interior (translateRegion (-offset) first))) :
    Disjoint (interior first)
      (interior (translateRegion offset second)) := by
  have htranslate (v : V) (region : Set V) :
      interior (translateRegion v region) =
        (fun x => v + x) '' interior region :=
    interior_translateRegion v region
  rw [htranslate] at h ⊢
  apply Set.disjoint_left.mpr
  rintro point hfirst ⟨other, hsecond, rfl⟩
  exact Set.disjoint_left.mp h hsecond
    ⟨offset + other, hfirst, by simp⟩

/-- Tiling of the plane is unchanged when the two lattice basis vectors are
exchanged; only the integer cell indices are reindexed. -/
theorem fundamentalCellCopies_swap_tiles_plane
    {V ι : Type*} [AddCommGroup V] [TopologicalSpace V]
    (u v : V) (tiles : ι → Set V)
    (h : CoversSpace (fundamentalCellCopies v u tiles) ∧
      InteriorsPairwiseDisjointIn (fundamentalCellCopies v u tiles)) :
    CoversSpace (fundamentalCellCopies u v tiles) ∧
      InteriorsPairwiseDisjointIn (fundamentalCellCopies u v tiles) := by
  refine ⟨?_, ?_⟩
  · intro point
    obtain ⟨ki, hki⟩ := h.1 point
    exact ⟨(ki.1.swap, ki.2), by
      rwa [← fundamentalCellCopies_swap u v tiles]⟩
  · intro ki kj hne
    have hne' :
        (ki.1.swap, ki.2) ≠ (kj.1.swap, kj.2) := by
      intro heq
      apply hne
      simpa using
        congrArg (fun index : (ℤ × ℤ) × ι => (index.1.swap, index.2)) heq
    have hdisjoint := h.2 _ _ hne'
    have hki' :
        fundamentalCellCopies u v tiles ki =
          fundamentalCellCopies v u tiles (ki.1.swap, ki.2) :=
      (fundamentalCellCopies_swap u v tiles (ki.1.swap, ki.2)).symm
    have hkj' :
        fundamentalCellCopies u v tiles kj =
          fundamentalCellCopies v u tiles (kj.1.swap, kj.2) :=
      (fundamentalCellCopies_swap u v tiles (kj.1.swap, kj.2)).symm
    simpa [hki', hkj'] using hdisjoint

private def unitFundamentalCell : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

@[expose] def integerCoordinateShift (ij : ℤ × ℤ) : ℝ × ℝ :=
  ((ij.1 : ℝ), (ij.2 : ℝ))

private theorem mem_interior_unitFundamentalCell {p : ℝ × ℝ} :
    p ∈ interior unitFundamentalCell ↔
      0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 := by
  change p ∈ interior
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ↔ _
  rw [interior_prod_eq]
  simp only [Set.mem_prod, interior_Icc, Set.mem_Ioo]
  simp only [and_assoc]

private theorem integerFundamentalCells_cover :
    CoversSpace (fun ij : ℤ × ℤ =>
      translateRegion (integerCoordinateShift ij) unitFundamentalCell) := by
  intro p
  let i : ℤ := ⌊p.1⌋
  let j : ℤ := ⌊p.2⌋
  have hi₀ : (i : ℝ) ≤ p.1 := by dsimp [i]; exact Int.floor_le _
  have hi₁ : p.1 < (i : ℝ) + 1 := by dsimp [i]; exact Int.lt_floor_add_one _
  have hj₀ : (j : ℝ) ≤ p.2 := by dsimp [j]; exact Int.floor_le _
  have hj₁ : p.2 < (j : ℝ) + 1 := by dsimp [j]; exact Int.lt_floor_add_one _
  refine ⟨(i, j), ?_⟩
  change p ∈ (fun q => integerCoordinateShift (i, j) + q) '' unitFundamentalCell
  refine ⟨(p.1 - i, p.2 - j), ?_, ?_⟩
  · simp only [unitFundamentalCell, Set.mem_prod, Set.mem_Icc]
    constructor
    · constructor <;> linarith
    · constructor <;> linarith
  · apply Prod.ext <;> simp [integerCoordinateShift]

private theorem integerFundamentalCells_interior_disjoint :
    ∀ ij kl : ℤ × ℤ, ij ≠ kl →
      Disjoint
        (interior (translateRegion (integerCoordinateShift ij) unitFundamentalCell))
        (interior (translateRegion (integerCoordinateShift kl) unitFundamentalCell)) := by
  intro ij kl hne
  apply Set.disjoint_left.mpr
  intro p hp hq
  rw [interior_translateRegion] at hp hq
  change p ∈ (fun q => integerCoordinateShift ij + q) '' interior unitFundamentalCell at hp
  change p ∈ (fun q => integerCoordinateShift kl + q) '' interior unitFundamentalCell at hq
  obtain ⟨p₁, hp₁, h₁⟩ := hp
  obtain ⟨p₂, hp₂, h₂⟩ := hq
  have hp₁' := mem_interior_unitFundamentalCell.mp hp₁
  have hp₂' := mem_interior_unitFundamentalCell.mp hp₂
  have hcoord₁ : (ij.1 : ℝ) + p₁.1 = p.1 := by
    simpa [integerCoordinateShift] using congrArg Prod.fst h₁
  have hcoord₂ : (kl.1 : ℝ) + p₂.1 = p.1 := by
    simpa [integerCoordinateShift] using congrArg Prod.fst h₂
  have hcoord₃ : (ij.2 : ℝ) + p₁.2 = p.2 := by
    simpa [integerCoordinateShift] using congrArg Prod.snd h₁
  have hcoord₄ : (kl.2 : ℝ) + p₂.2 = p.2 := by
    simpa [integerCoordinateShift] using congrArg Prod.snd h₂
  have hindices : ij.1 ≠ kl.1 ∨ ij.2 ≠ kl.2 := by
    by_contra h
    push Not at h
    apply hne
    exact Prod.ext h.1 h.2
  rcases hindices with h | h
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have hgap : (ij.1 : ℝ) + 1 ≤ (kl.1 : ℝ) := by
        exact_mod_cast (show ij.1 + 1 ≤ kl.1 by omega)
      linarith [hp₁'.2.1, hp₂'.1]
    · have hgap : (kl.1 : ℝ) + 1 ≤ (ij.1 : ℝ) := by
        exact_mod_cast (show kl.1 + 1 ≤ ij.1 by omega)
      linarith [hp₂'.2.1, hp₁'.1]
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have hgap : (ij.2 : ℝ) + 1 ≤ (kl.2 : ℝ) := by
        exact_mod_cast (show ij.2 + 1 ≤ kl.2 by omega)
      linarith [hp₁'.2.2.2, hp₂'.2.2.1]
    · have hgap : (kl.2 : ℝ) + 1 ≤ (ij.2 : ℝ) := by
        exact_mod_cast (show kl.2 + 1 ≤ ij.2 by omega)
      linarith [hp₂'.2.2.2, hp₁'.2.2.1]

/-- Signed area determinant of two vectors in the real plane. -/
@[expose] def parallelogramDet (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

@[expose] noncomputable def parallelogramCoordinates (u v p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 * v.2 - p.2 * v.1) / parallelogramDet u v,
    (u.1 * p.2 - u.2 * p.1) / parallelogramDet u v)

@[expose] def parallelogramPoint (u v q : ℝ × ℝ) : ℝ × ℝ :=
  q.1 • u + q.2 • v

private theorem parallelogramCoordinates_point (u v : ℝ × ℝ)
    (hdet : parallelogramDet u v ≠ 0) (q : ℝ × ℝ) :
    parallelogramCoordinates u v (parallelogramPoint u v q) = q := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  rcases q with ⟨a, b⟩
  change u₁ * v₂ - u₂ * v₁ ≠ 0 at hdet
  have hdet' : u₁ * v₂ - v₁ * u₂ ≠ 0 := by
    rw [mul_comm v₁ u₂]
    exact hdet
  simp [parallelogramCoordinates, parallelogramPoint, parallelogramDet,
    Prod.smul_mk]
  constructor <;> field_simp [hdet'] <;> ring

theorem parallelogramPoint_coordinates (u v : ℝ × ℝ)
    (hdet : parallelogramDet u v ≠ 0) (p : ℝ × ℝ) :
    parallelogramPoint u v (parallelogramCoordinates u v p) = p := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  rcases p with ⟨x, y⟩
  change u₁ * v₂ - u₂ * v₁ ≠ 0 at hdet
  have hdet' : v₂ * u₁ - v₁ * u₂ ≠ 0 := by
    rw [mul_comm v₂ u₁, mul_comm v₁ u₂]
    exact hdet
  simp [parallelogramCoordinates, parallelogramPoint, parallelogramDet,
    Prod.smul_mk]
  constructor <;> field_simp [hdet'] <;> ring

theorem parallelogramCoordinates_add (u v p q : ℝ × ℝ) :
    parallelogramCoordinates u v (p + q) =
      parallelogramCoordinates u v p + parallelogramCoordinates u v q := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  ext <;>
  simp [parallelogramCoordinates, parallelogramDet]
  <;> ring

/-- The first basis coordinate changes by the determinant with the second
basis vector. -/
theorem parallelogramCoordinates_fst_sub_mul (u v p q : ℝ × ℝ)
    (hdet : parallelogramDet u v ≠ 0) :
    parallelogramDet u v *
        ((parallelogramCoordinates u v p).1 -
          (parallelogramCoordinates u v q).1) =
      parallelogramDet (p - q) v := by
  change (u.1 * v.2 - u.2 * v.1) *
      ((p.1 * v.2 - p.2 * v.1) / (u.1 * v.2 - u.2 * v.1) -
        (q.1 * v.2 - q.2 * v.1) / (u.1 * v.2 - u.2 * v.1)) =
    (p.1 - q.1) * v.2 - (p.2 - q.2) * v.1
  have hdet' : u.1 * v.2 - u.2 * v.1 ≠ 0 := hdet
  field_simp [hdet']
  ring

/-- The second basis coordinate changes by the determinant with the first
basis vector. -/
theorem parallelogramCoordinates_snd_sub_mul (u v p q : ℝ × ℝ)
    (hdet : parallelogramDet u v ≠ 0) :
    parallelogramDet u v *
        ((parallelogramCoordinates u v p).2 -
          (parallelogramCoordinates u v q).2) =
      parallelogramDet u (p - q) := by
  change (u.1 * v.2 - u.2 * v.1) *
      ((u.1 * p.2 - u.2 * p.1) / (u.1 * v.2 - u.2 * v.1) -
        (u.1 * q.2 - u.2 * q.1) / (u.1 * v.2 - u.2 * v.1)) =
    u.1 * (p.2 - q.2) - u.2 * (p.1 - q.1)
  have hdet' : u.1 * v.2 - u.2 * v.1 ≠ 0 := hdet
  field_simp [hdet']
  ring

private noncomputable def parallelogramCoordinateHomeomorph (u v : ℝ × ℝ)
    (hdet : parallelogramDet u v ≠ 0) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := parallelogramCoordinates u v
  invFun := parallelogramPoint u v
  left_inv := parallelogramPoint_coordinates u v hdet
  right_inv := parallelogramCoordinates_point u v hdet
  continuous_toFun := by fun_prop [parallelogramCoordinates, parallelogramDet]
  continuous_invFun := by fun_prop [parallelogramPoint]

/-- Closed fundamental parallelogram expressed in coordinates of its basis. -/
noncomputable def latticeParallelogram (u v : ℝ × ℝ)
    (hdet : parallelogramDet u v ≠ 0) : Set (ℝ × ℝ) :=
  (parallelogramCoordinateHomeomorph u v hdet) ⁻¹' unitFundamentalCell

/-- Membership in the closed fundamental parallelogram is equivalent to both
basis coordinates lying in the unit interval. -/
theorem mem_latticeParallelogram_iff (u v : ℝ × ℝ)
    (hdet : parallelogramDet u v ≠ 0) (p : ℝ × ℝ) :
    p ∈ latticeParallelogram u v hdet ↔
      0 ≤ (parallelogramCoordinates u v p).1 ∧
      (parallelogramCoordinates u v p).1 ≤ 1 ∧
      0 ≤ (parallelogramCoordinates u v p).2 ∧
      (parallelogramCoordinates u v p).2 ≤ 1 := by
  change parallelogramCoordinates u v p ∈ unitFundamentalCell ↔ _
  simp only [unitFundamentalCell, Set.mem_prod, Set.mem_Icc]
  simp only [and_assoc]

theorem parallelogramCoordinates_latticeShift (u v : ℝ × ℝ)
    (hdet : parallelogramDet u v ≠ 0) (ij : ℤ × ℤ) :
    parallelogramCoordinates u v (latticeShift u v ij) =
      integerCoordinateShift ij := by
  have hpoint : parallelogramPoint u v (integerCoordinateShift ij) =
      latticeShift u v ij := by
    rcases ij with ⟨i, j⟩
    change (i : ℝ) • u + (j : ℝ) • v = i • u + j • v
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  rw [← hpoint]
  exact parallelogramCoordinates_point u v hdet _

private theorem parallelogramCoordinates_interior (u v : ℝ × ℝ)
    (hdet : parallelogramDet u v ≠ 0) {p : ℝ × ℝ}
    (hp : p ∈ interior (latticeParallelogram u v hdet)) :
    parallelogramCoordinates u v p ∈ interior unitFundamentalCell := by
  let e := parallelogramCoordinateHomeomorph u v hdet
  have hcell : e '' latticeParallelogram u v hdet = unitFundamentalCell := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hq
      refine ⟨e.symm q, ?_, ?_⟩
      · change e (e.symm q) ∈ unitFundamentalCell
        simpa using hq
      · exact e.apply_symm_apply q
  have himage : e p ∈ e '' interior (latticeParallelogram u v hdet) :=
    ⟨p, hp, rfl⟩
  rw [e.image_interior, hcell] at himage
  exact himage

private theorem latticeParallelogram_cells_cover (u v : ℝ × ℝ)
    (hdet : parallelogramDet u v ≠ 0) :
    CoversSpace (fun ij : ℤ × ℤ =>
      translateRegion (latticeShift u v ij) (latticeParallelogram u v hdet)) := by
  intro p
  let e := parallelogramCoordinateHomeomorph u v hdet
  obtain ⟨ij, hcoords⟩ := integerFundamentalCells_cover (e p)
  change e p ∈ (fun q => integerCoordinateShift ij + q) '' unitFundamentalCell at hcoords
  obtain ⟨q, hq, hcoordsEq⟩ := hcoords
  let y := e.symm q
  have hy : y ∈ latticeParallelogram u v hdet := by
    change e y ∈ unitFundamentalCell
    rw [show e y = q by simp [y]]
    exact hq
  have hxy : latticeShift u v ij + y = p := by
    apply e.injective
    have hsum : e (latticeShift u v ij + y) =
        e (latticeShift u v ij) + e y := by
      change parallelogramCoordinates u v (latticeShift u v ij + y) = _
      exact parallelogramCoordinates_add u v _ _
    have hshift : e (latticeShift u v ij) = integerCoordinateShift ij := by
      change parallelogramCoordinates u v (latticeShift u v ij) = _
      exact parallelogramCoordinates_latticeShift u v hdet ij
    have hycoord : e y = q := by simp [y]
    calc
      e (latticeShift u v ij + y) = e (latticeShift u v ij) + e y := hsum
      _ = integerCoordinateShift ij + q := by rw [hshift, hycoord]
      _ = e p := hcoordsEq
  refine ⟨ij, ?_⟩
  change p ∈ (fun z => latticeShift u v ij + z) '' latticeParallelogram u v hdet
  exact ⟨y, hy, hxy⟩

private theorem latticeParallelogram_cells_interior_disjoint (u v : ℝ × ℝ)
    (hdet : parallelogramDet u v ≠ 0) :
    ∀ ij kl : ℤ × ℤ, ij ≠ kl →
      Disjoint
        (interior (translateRegion (latticeShift u v ij) (latticeParallelogram u v hdet)))
        (interior (translateRegion (latticeShift u v kl) (latticeParallelogram u v hdet))) := by
  intro ij kl hne
  apply Set.disjoint_left.mpr
  intro p hp hq
  rw [interior_translateRegion] at hp hq
  change p ∈ (fun y => latticeShift u v ij + y) ''
      interior (latticeParallelogram u v hdet) at hp
  change p ∈ (fun y => latticeShift u v kl + y) ''
      interior (latticeParallelogram u v hdet) at hq
  obtain ⟨p₁, hp₁, h₁⟩ := hp
  obtain ⟨p₂, hp₂, h₂⟩ := hq
  let e := parallelogramCoordinateHomeomorph u v hdet
  have he₁ : e p ∈ interior
      (translateRegion (integerCoordinateShift ij) unitFundamentalCell) := by
    rw [interior_translateRegion]
    change e p ∈ (fun q => integerCoordinateShift ij + q) ''
      interior unitFundamentalCell
    refine ⟨parallelogramCoordinates u v p₁,
      parallelogramCoordinates_interior u v hdet hp₁, ?_⟩
    have h := congrArg e h₁
    change parallelogramCoordinates u v (latticeShift u v ij + p₁) =
      parallelogramCoordinates u v p at h
    rw [parallelogramCoordinates_add, parallelogramCoordinates_latticeShift u v hdet] at h
    change integerCoordinateShift ij + parallelogramCoordinates u v p₁ =
      parallelogramCoordinates u v p
    exact h
  have he₂ : e p ∈ interior
      (translateRegion (integerCoordinateShift kl) unitFundamentalCell) := by
    rw [interior_translateRegion]
    change e p ∈ (fun q => integerCoordinateShift kl + q) ''
      interior unitFundamentalCell
    refine ⟨parallelogramCoordinates u v p₂,
      parallelogramCoordinates_interior u v hdet hp₂, ?_⟩
    have h := congrArg e h₂
    change parallelogramCoordinates u v (latticeShift u v kl + p₂) =
      parallelogramCoordinates u v p at h
    rw [parallelogramCoordinates_add, parallelogramCoordinates_latticeShift u v hdet] at h
    change integerCoordinateShift kl + parallelogramCoordinates u v p₂ =
      parallelogramCoordinates u v p
    exact h
  exact (Set.disjoint_left.mp (integerFundamentalCells_interior_disjoint ij kl hne)) he₁ he₂

/-- Every non-degenerate lattice parallelogram is a fundamental domain:
its integer translates cover the plane and have pairwise-disjoint interiors. -/
theorem latticeParallelogram_translates_tile_plane (u v : ℝ × ℝ)
    (hdet : parallelogramDet u v ≠ 0) :
    CoversSpace (fun ij : ℤ × ℤ =>
      translateRegion (latticeShift u v ij) (latticeParallelogram u v hdet)) ∧
      (∀ ij kl : ℤ × ℤ, ij ≠ kl →
        Disjoint
          (interior (translateRegion (latticeShift u v ij)
            (latticeParallelogram u v hdet)))
          (interior (translateRegion (latticeShift u v kl)
            (latticeParallelogram u v hdet)))) :=
  ⟨latticeParallelogram_cells_cover u v hdet,
    latticeParallelogram_cells_interior_disjoint u v hdet⟩

/-- A partition of one fundamental cell lifts to a tiling of the whole space
under the cell translations. The hypotheses state that the cell translates
cover the space and have pairwise-disjoint interiors. -/
theorem fundamentalCell_partition_lifts
    {V ι : Type*} [AddGroup V] [TopologicalSpace V] [Finite ι]
    [ContinuousAdd V] [ContinuousNeg V]
    (u v : V) (cell : Set V) (tiles : ι → Set V)
    (hcellCover : CoversSpace
      (fun ij : ℤ × ℤ => translateRegion (latticeShift u v ij) cell))
    (hcellDisjoint : ∀ ij kl : ℤ × ℤ, ij ≠ kl →
      Disjoint (interior (translateRegion (latticeShift u v ij) cell))
        (interior (translateRegion (latticeShift u v kl) cell)))
    (htilesContained : ∀ i, tiles i ⊆ cell)
    (htilesCover : ∀ x, x ∈ cell → ∃ i, x ∈ tiles i)
    (htilesDisjoint : InteriorsPairwiseDisjointIn tiles) :
    CoversSpace (fundamentalCellCopies u v tiles) ∧
      InteriorsPairwiseDisjointIn (fundamentalCellCopies u v tiles) := by
  constructor
  · intro x
    obtain ⟨ij, hk⟩ := hcellCover x
    change x ∈ (fun y => latticeShift u v ij + y) '' cell at hk
    obtain ⟨y, hy, hxy⟩ := hk
    obtain ⟨i, hi⟩ := htilesCover y hy
    refine ⟨(ij, i), ?_⟩
    change x ∈ (fun y => latticeShift u v ij + y) '' tiles i
    exact ⟨y, hi, hxy⟩
  · intro ⟨ij, i⟩ ⟨kl, j⟩ hne
    apply Set.disjoint_left.mpr
    intro x hx₁ hx₂
    change x ∈ interior (translateRegion (latticeShift u v ij) (tiles i)) at hx₁
    change x ∈ interior (translateRegion (latticeShift u v kl) (tiles j)) at hx₂
    rw [interior_translateRegion] at hx₁ hx₂
    change x ∈ (fun y => latticeShift u v ij + y) '' interior (tiles i) at hx₁
    change x ∈ (fun y => latticeShift u v kl + y) '' interior (tiles j) at hx₂
    obtain ⟨x₁, hx₁, h₁⟩ := hx₁
    obtain ⟨x₂, hx₂, h₂⟩ := hx₂
    by_cases hkl : ij = kl
    · subst kl
      have hij : i ≠ j := by
        intro hij
        apply hne
        subst j
        rfl
      have hx12 : x₁ = x₂ := by
        apply add_left_cancel
        exact h₁.trans h₂.symm
      subst x₂
      exact (Set.disjoint_left.mp (htilesDisjoint i j hij)) hx₁ hx₂
    · have hcell₁ :
        x ∈ interior (translateRegion (latticeShift u v ij) cell) := by
        rw [interior_translateRegion]
        change x ∈ (fun y => latticeShift u v ij + y) '' interior cell
        exact ⟨x₁, interior_mono (htilesContained i) hx₁, h₁⟩
      have hcell₂ :
        x ∈ interior (translateRegion (latticeShift u v kl) cell) := by
        rw [interior_translateRegion]
        change x ∈ (fun y => latticeShift u v kl + y) '' interior cell
        exact ⟨x₂, interior_mono (htilesContained j) hx₂, h₂⟩
      exact (Set.disjoint_left.mp (hcellDisjoint ij kl hkl)) hcell₁ hcell₂

/-- Lattice shifts respect addition of their integer index pairs. -/
private theorem latticeShift_add {V : Type*} [AddCommGroup V]
    (u v : V) (ij kl : ℤ × ℤ) :
    latticeShift u v (ij + kl) =
      latticeShift u v ij + latticeShift u v kl := by
  rcases ij with ⟨i, j⟩
  rcases kl with ⟨k, l⟩
  simp only [latticeShift, Prod.fst_add, Prod.snd_add, add_zsmul]
  abel

/-- Every lattice translate of a tile family covers the plane when the
fundamental cell is covered by some translated tile. Pairwise disjointness
reduces to every relative translate of the base family. -/
theorem fundamentalCell_cover_lifts
    {V ι : Type*} [AddCommGroup V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousNeg V]
    (u v : V) (cell : Set V) (tiles : ι → Set V)
    (hcellCover : CoversSpace
      (fun ij : ℤ × ℤ => translateRegion (latticeShift u v ij) cell))
    (hcover : ∀ x, x ∈ cell →
      ∃ ki : (ℤ × ℤ) × ι, x ∈ fundamentalCellCopies u v tiles ki)
    (hdisjoint : ∀ (i j : ι) (kl : ℤ × ℤ),
      kl ≠ (0, 0) ∨ i ≠ j →
        Disjoint (interior (tiles i))
          (interior (translateRegion (latticeShift u v kl) (tiles j)))) :
    CoversSpace (fundamentalCellCopies u v tiles) ∧
      InteriorsPairwiseDisjointIn (fundamentalCellCopies u v tiles) := by
  constructor
  · intro x
    obtain ⟨ij, hxcell⟩ := hcellCover x
    change x ∈ (fun y => latticeShift u v ij + y) '' cell at hxcell
    obtain ⟨y, hycell, hxy⟩ := hxcell
    have hxy' : latticeShift u v ij + y = x := by simpa using hxy
    obtain ⟨⟨kl, i⟩, hytile⟩ := hcover y hycell
    change y ∈ (fun z => latticeShift u v kl + z) '' tiles i at hytile
    obtain ⟨z, hztile, hyz⟩ := hytile
    have hyz' : latticeShift u v kl + z = y := by simpa using hyz
    refine ⟨(ij + kl, i), ?_⟩
    change x ∈ (fun w => latticeShift u v (ij + kl) + w) '' tiles i
    refine ⟨z, hztile, ?_⟩
    calc
      latticeShift u v (ij + kl) + z =
          latticeShift u v ij + (latticeShift u v kl + z) := by
            rw [latticeShift_add]
            abel
      _ = x := by
        calc
          latticeShift u v ij + (latticeShift u v kl + z) =
              latticeShift u v ij + y := by rw [hyz']
          _ = x := hxy'
  · intro ⟨ij, i⟩ ⟨kl, j⟩ hne
    apply Set.disjoint_left.mpr
    intro x hx₁ hx₂
    change x ∈ interior
      (translateRegion (latticeShift u v ij) (tiles i)) at hx₁
    change x ∈ interior
      (translateRegion (latticeShift u v kl) (tiles j)) at hx₂
    rw [interior_translateRegion] at hx₁ hx₂
    change x ∈ (fun p => latticeShift u v ij + p) '' interior (tiles i) at hx₁
    change x ∈ (fun q => latticeShift u v kl + q) '' interior (tiles j) at hx₂
    obtain ⟨p, hp, hx₁⟩ := hx₁
    obtain ⟨q, hq, hx₂⟩ := hx₂
    let delta : ℤ × ℤ := (kl.1 - ij.1, kl.2 - ij.2)
    have hdelta : delta ≠ (0, 0) ∨ i ≠ j := by
      by_cases hzero : delta = (0, 0)
      · right
        intro hij
        apply hne
        apply Prod.ext
        · apply Prod.ext
          · have h : kl.1 - ij.1 = 0 := by
              simpa [delta] using congrArg Prod.fst hzero
            exact (Int.sub_eq_zero.mp h).symm
          · have h : kl.2 - ij.2 = 0 := by
              simpa [delta] using congrArg Prod.snd hzero
            exact (Int.sub_eq_zero.mp h).symm
        · exact hij
      · exact Or.inl hzero
    have hshift : latticeShift u v delta =
        latticeShift u v kl - latticeShift u v ij := by
      rcases ij with ⟨i₀, j₀⟩
      rcases kl with ⟨k₀, l₀⟩
      change (k₀ - i₀) • u + (l₀ - j₀) • v =
        (k₀ • u + l₀ • v) - (i₀ • u + j₀ • v)
      simp only [sub_zsmul]
      abel
    have hx₁'' : latticeShift u v ij + p = x := by simpa using hx₁
    have hx₂'' : latticeShift u v kl + q = x := by simpa using hx₂
    have hx₁' : x = latticeShift u v ij + p := hx₁''.symm
    have hx₂' : x = latticeShift u v kl + q := hx₂''.symm
    have hpTranslated : p ∈
        interior (translateRegion (latticeShift u v delta) (tiles j)) := by
      rw [interior_translateRegion]
      change p ∈ (fun z => latticeShift u v delta + z) '' interior (tiles j)
      refine ⟨q, hq, ?_⟩
      calc
        latticeShift u v delta + q =
            -latticeShift u v ij + (latticeShift u v kl + q) := by
              rw [hshift]
              abel
        _ = p := by
          calc
            -latticeShift u v ij + (latticeShift u v kl + q) =
                -latticeShift u v ij + x := by rw [← hx₂']
            _ = -latticeShift u v ij + (latticeShift u v ij + p) := by
                rw [hx₁']
            _ = p := by abel
    exact (Set.disjoint_left.mp (hdisjoint i j delta hdelta)) hp hpTranslated

/-- A finite partition of a non-degenerate lattice parallelogram lifts to a
whole-plane tiling. -/
theorem latticeParallelogram_partition_lifts {ι : Type*} [Finite ι]
    (u v : ℝ × ℝ) (hdet : parallelogramDet u v ≠ 0)
    (tiles : ι → Set (ℝ × ℝ))
    (htilesContained : ∀ i, tiles i ⊆ latticeParallelogram u v hdet)
    (htilesCover : ∀ x, x ∈ latticeParallelogram u v hdet →
      ∃ i, x ∈ tiles i)
    (htilesDisjoint : InteriorsPairwiseDisjointIn tiles) :
    CoversSpace (fundamentalCellCopies u v tiles) ∧
      InteriorsPairwiseDisjointIn (fundamentalCellCopies u v tiles) := by
  obtain ⟨hcellCover, hcellDisjoint⟩ :=
    latticeParallelogram_translates_tile_plane u v hdet
  exact fundamentalCell_partition_lifts u v (latticeParallelogram u v hdet)
    tiles hcellCover hcellDisjoint htilesContained htilesCover htilesDisjoint

/-- Coverage transports between arbitrary homeomorphic spaces. -/
theorem homeomorph_image_preserves_coverageIn {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (tiles : ι → Set X) (hcover : CoversSpace tiles) :
    CoversSpace (fun i => h '' tiles i) := by
  intro z
  obtain ⟨x, hx⟩ := h.surjective z
  obtain ⟨i, hxi⟩ := hcover x
  exact ⟨i, ⟨x, hxi, hx⟩⟩

/-- Interior-disjointness transports between arbitrary homeomorphic spaces. -/
theorem homeomorph_image_preserves_interior_disjointnessIn {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (tiles : ι → Set X) (hdisjoint : InteriorsPairwiseDisjointIn tiles) :
    InteriorsPairwiseDisjointIn (fun i => h '' tiles i) := by
  intro i j hij
  rw [← h.image_interior (tiles i), ← h.image_interior (tiles j)]
  apply Set.disjoint_left.mpr
  intro z hz_i hz_j
  rcases hz_i with ⟨x, hx, hxz⟩
  rcases hz_j with ⟨y, hy, hyz⟩
  have hxy : x = y := h.injective (hxz.trans hyz.symm)
  subst y
  exact (Set.disjoint_left.mp (hdisjoint i j hij)) hx hy

/-- A homeomorphism transports both defining properties of a tiling. -/
theorem homeomorph_preserves_tiles_plane {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (tiles : ι → Set X)
    (htiles : CoversSpace tiles ∧ InteriorsPairwiseDisjointIn tiles) :
    CoversSpace (fun i => h '' tiles i) ∧
      InteriorsPairwiseDisjointIn (fun i => h '' tiles i) :=
  ⟨homeomorph_image_preserves_coverageIn h tiles htiles.1,
    homeomorph_image_preserves_interior_disjointnessIn h tiles htiles.2⟩

/-- A homeomorphism transports coverage of the complex plane. -/
theorem homeomorph_image_preserves_coverage {ι : Type*} (h : ℂ ≃ₜ ℂ)
    (tiles : ι → Set ℂ) (hcover : CoversPlane tiles) :
    CoversPlane (fun i => (h : ℂ → ℂ) '' tiles i) :=
  homeomorph_image_preserves_coverageIn h tiles hcover

/-- A homeomorphism transports interior-disjointness of a complex-plane family. -/
theorem homeomorph_image_preserves_interior_disjointness {ι : Type*}
    (h : ℂ ≃ₜ ℂ) (tiles : ι → Set ℂ)
    (hdisjoint : InteriorsPairwiseDisjoint tiles) :
    InteriorsPairwiseDisjoint (fun i => (h : ℂ → ℂ) '' tiles i) :=
  homeomorph_image_preserves_interior_disjointnessIn h tiles hdisjoint

/-- Use the Euclidean complex metric, not the default product metric, when
transporting rigid motions to the real coordinate plane. -/
theorem euclideanIsometry_preserves_tiles_plane {ι : Type*} (h : ℂ ≃ᵢ ℂ)
    (tiles : ι → Set (ℝ × ℝ))
    (htiles : CoversSpace tiles ∧ InteriorsPairwiseDisjointIn tiles) :
    let e := Complex.equivRealProdCLM.toHomeomorph
    CoversSpace (fun i => (fun x => e (h (e.symm x))) '' tiles i) ∧
      InteriorsPairwiseDisjointIn
        (fun i => (fun x => e (h (e.symm x))) '' tiles i) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  exact homeomorph_preserves_tiles_plane
    (e.symm.trans (h.toHomeomorph.trans e)) tiles htiles

/-- Nonzero uniform scalings are homeomorphisms; zero is excluded. -/
noncomputable def scaleHomeomorph {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (c : ℝ) (hc : c ≠ 0) : V ≃ₜ V :=
  Homeomorph.smulOfNeZero c hc

theorem scaleHomeomorph_preserves_tiles_plane {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ) (hc : c ≠ 0)
    (tiles : ι → Set V)
    (htiles : CoversSpace tiles ∧ InteriorsPairwiseDisjointIn tiles) :
    CoversSpace (fun i => (fun x => c • x) '' tiles i) ∧
      InteriorsPairwiseDisjointIn (fun i => (fun x => c • x) '' tiles i) :=
  homeomorph_preserves_tiles_plane (scaleHomeomorph c hc) tiles htiles

/-- Rigid motions transport polygon tilings as hulls of the transformed
vertices, not merely as images of arbitrary regions. -/
theorem affineIsometry_preserves_polygon_tiling {ι : Type*}
    (h : ℂ ≃ᵃⁱ[ℝ] ℂ) (vertices : ι → Set ℂ)
    (htiles : CoversSpace (fun i => convexHull ℝ (vertices i)) ∧
      InteriorsPairwiseDisjointIn (fun i => convexHull ℝ (vertices i))) :
    CoversSpace (fun i => convexHull ℝ (h '' vertices i)) ∧
      InteriorsPairwiseDisjointIn (fun i => convexHull ℝ (h '' vertices i)) := by
  have himage (s : Set ℂ) :
      h '' convexHull ℝ s = convexHull ℝ (h '' s) :=
    h.toAffineEquiv.toAffineMap.image_convexHull s
  have result := homeomorph_preserves_tiles_plane h.toHomeomorph
    (fun i => convexHull ℝ (vertices i)) htiles
  change CoversSpace (fun i => h '' convexHull ℝ (vertices i)) ∧
    InteriorsPairwiseDisjointIn (fun i => h '' convexHull ℝ (vertices i)) at result
  simpa only [himage] using result

/-- The same Euclidean polygon theorem on the real-coordinate families used
by the periodic models. The coordinate bridge is linear, so it preserves hulls. -/
theorem euclideanAffineIsometry_preserves_polygon_tiling {ι : Type*}
    (h : ℂ ≃ᵃⁱ[ℝ] ℂ) (vertices : ι → Set (ℝ × ℝ))
    (htiles : CoversSpace (fun i => convexHull ℝ (vertices i)) ∧
      InteriorsPairwiseDisjointIn (fun i => convexHull ℝ (vertices i))) :
    let e := Complex.equivRealProdCLM
    CoversSpace (fun i => convexHull ℝ ((fun x => e (h (e.symm x))) '' vertices i)) ∧
      InteriorsPairwiseDisjointIn
        (fun i => convexHull ℝ ((fun x => e (h (e.symm x))) '' vertices i)) := by
  let e := Complex.equivRealProdCLM
  let a := e.toLinearEquiv.toAffineEquiv
  let f := a.symm.trans (h.toAffineEquiv.trans a)
  have himage (s : Set (ℝ × ℝ)) :
      (fun x => e (h (e.symm x))) '' convexHull ℝ s =
        convexHull ℝ ((fun x => e (h (e.symm x))) '' s) :=
    f.toAffineMap.image_convexHull s
  have result := homeomorph_preserves_tiles_plane
    (e.toHomeomorph.symm.trans (h.toHomeomorph.trans e.toHomeomorph))
    (fun i => convexHull ℝ (vertices i)) htiles
  change CoversSpace (fun i => (fun x => e (h (e.symm x))) '' convexHull ℝ (vertices i)) ∧
    InteriorsPairwiseDisjointIn
      (fun i => (fun x => e (h (e.symm x))) '' convexHull ℝ (vertices i)) at result
  simpa only [himage] using result

theorem scaleHomeomorph_preserves_polygon_tiling {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ) (hc : c ≠ 0)
    (vertices : ι → Set V)
    (htiles : CoversSpace (fun i => convexHull ℝ (vertices i)) ∧
      InteriorsPairwiseDisjointIn (fun i => convexHull ℝ (vertices i))) :
    CoversSpace (fun i => convexHull ℝ ((fun x => c • x) '' vertices i)) ∧
      InteriorsPairwiseDisjointIn
        (fun i => convexHull ℝ ((fun x => c • x) '' vertices i)) := by
  have himage (s : Set V) :
      (fun x => c • x) '' convexHull ℝ s = convexHull ℝ ((fun x => c • x) '' s) :=
    (c • (LinearMap.id : V →ₗ[ℝ] V)).toAffineMap.image_convexHull s
  simpa only [himage] using
    scaleHomeomorph_preserves_tiles_plane c hc
      (fun i => convexHull ℝ (vertices i)) htiles

/-- The distinct-index reversed-edge property after embedding and mapping all
vertices of a periodic specification. -/
def MappedInfiniteEdgeMatched {d : Int} (spec : PeriodicSpec d) (scale : ℝ)
    (f : ℂ → ℂ) : Prop :=
    ∀ (i j : Int) (t : Nat), t < spec.cellTiles.size →
      ∀ (e : Nat), e < spec.cellTiles[t]!.vertices.size →
        ∃ (i' j' : Int) (t' e' : Nat),
          t' < spec.cellTiles.size ∧
          e' < spec.cellTiles[t']!.vertices.size ∧
          (i' ≠ i ∨ j' ≠ j ∨ t' ≠ t) ∧
          f (PointQ.toComplex scale (spec.tileAt i' j' t').vertices[e']!) =
            f (PointQ.toComplex scale
              (spec.tileAt i j t).vertices[(e + 1) % spec.cellTiles[t]!.vertices.size]!) ∧
          f (PointQ.toComplex scale
              (spec.tileAt i' j' t').vertices[(e' + 1) % spec.cellTiles[t']!.vertices.size]!) =
            f (PointQ.toComplex scale (spec.tileAt i j t).vertices[e]!)

/-- Every reversed edge partner remains a partner after the same point map is
applied to the complex embedding of every vertex. -/
theorem mapped_infinite_edge_partners {d : Int} (spec : PeriodicSpec d)
    (hmatch : spec.InfiniteEdgeMatched) (scale : ℝ) (f : ℂ → ℂ) :
    spec.MappedInfiniteEdgeMatched scale f := by
  intro i j t ht e he
  obtain ⟨i', j', t', e', ht', he', hdistinct, hfirst, hsecond⟩ :=
    hmatch i j t ht e he
  exact ⟨i', j', t', e', ht', he', hdistinct,
    congrArg (f ∘ PointQ.toComplex scale) hfirst,
    congrArg (f ∘ PointQ.toComplex scale) hsecond⟩

/-- An isometry preserves squared edge lengths, including under reflection. -/
theorem isometry_normSq_sub (f : ℂ → ℂ) (hf : Isometry f) (a b : ℂ) :
    Complex.normSq (f a - f b) = Complex.normSq (a - b) := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  rw [← dist_eq_norm, ← dist_eq_norm, hf.dist_eq]

/-- Isometries preserve the dot product of two edges sharing a vertex. -/
theorem isometry_edge_dot (f : ℂ → ℂ) (hf : Isometry f) (a b c : ℂ) :
    (f a - f b).re * (f c - f b).re + (f a - f b).im * (f c - f b).im =
      (a - b).re * (c - b).re + (a - b).im * (c - b).im := by
  have hab := isometry_normSq_sub f hf a b
  have hcb := isometry_normSq_sub f hf c b
  have hac := isometry_normSq_sub f hf a c
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at *
  nlinarith

/-- Uniform scaling multiplies squared edge lengths by the square of its
factor, including for negative factors. -/
theorem scale_normSq_sub (c : ℝ) (a b : ℂ) :
    Complex.normSq (c • a - c • b) = c ^ 2 * Complex.normSq (a - b) := by
  simp [Complex.normSq_apply]
  ring

/-- Both edge dot products and squared lengths acquire the same factor, so
nonzero uniform scaling leaves angles unchanged. -/
theorem scale_edge_dot (s : ℝ) (a b c : ℂ) :
    (s • a - s • b).re * (s • c - s • b).re +
        (s • a - s • b).im * (s • c - s • b).im =
      s ^ 2 * ((a - b).re * (c - b).re + (a - b).im * (c - b).im) := by
  simp
  ring

/-- A regular exact tile keeps its edge lengths and interior dot products
after embedding and applying any isometry. -/
theorem isometry_tile_regular {d : Int} (hd : 0 ≤ d) (spec : PeriodicSpec d)
    (tile : PeriodicTile d) (scale : ℝ) (hreg : spec.tileIsRegular tile = true)
    (f : ℂ → ℂ) (hf : Isometry f) :
    ∃ expectedDot, spec.expectedInteriorDot tile.sides = some expectedDot ∧
      0 < tile.sides ∧ tile.vertices.size = tile.sides ∧
      ∀ i, i < tile.vertices.size →
        let cur := f (PointQ.toComplex scale tile.vertices[i]!)
        let nxt := f (PointQ.toComplex scale tile.vertices[(i + 1) % tile.vertices.size]!)
        let prv := f (PointQ.toComplex scale
          tile.vertices[(i + tile.vertices.size - 1) % tile.vertices.size]!)
        Complex.normSq (nxt - cur) = scale ^ 2 * spec.edgeLengthSq.toReal ∧
        (prv - cur).re * (nxt - cur).re + (prv - cur).im * (nxt - cur).im =
          scale ^ 2 * expectedDot.toReal := by
  obtain ⟨dot, hdot, hpos, hsize, hall⟩ := tileIsRegular_toComplex hd spec tile scale hreg
  refine ⟨dot, hdot, hpos, hsize, ?_⟩
  intro i hi
  obtain ⟨hlen, hangle⟩ := hall i hi
  constructor
  · rw [isometry_normSq_sub f hf]
    exact hlen
  · rw [isometry_edge_dot f hf]
    exact hangle

/-- A real affine map, expressed in complex coordinates. -/
noncomputable def affineMap (a b c d : ℝ) (offset z : ℂ) : ℂ :=
  ⟨a * z.re + b * z.im + offset.re, c * z.re + d * z.im + offset.im⟩

/-- Invertibility prevents an affine map from collapsing distinct vertices. -/
theorem affineMap_injective (a b c d : ℝ) (offset : ℂ)
    (hdet : a * d - b * c ≠ 0) : Function.Injective (affineMap a b c d offset) := by
  intro z w h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [affineMap] at hr hi
  have hx : (a * d - b * c) * (z.re - w.re) = 0 := by
    linear_combination d * hr - b * hi
  have hy : (a * d - b * c) * (z.im - w.im) = 0 := by
    linear_combination a * hi - c * hr
  apply Complex.ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet)

/-- The oriented double area of a triangle scales by the determinant. -/
theorem affineMap_signed_area (a b c d : ℝ) (offset p q r : ℂ) :
    let f := affineMap a b c d offset
    (f q - f p).re * (f r - f p).im - (f q - f p).im * (f r - f p).re =
      (a * d - b * c) *
        ((q - p).re * (r - p).im - (q - p).im * (r - p).re) := by
  simp only [affineMap, Complex.sub_re, Complex.sub_im]
  ring

/-- Map the unit equilateral triangle to the triangle with the specified base
and apex. The map is invertible when the base and apex height are nonzero. -/
noncomputable def triangleMap (base apexX apexY : ℝ) : ℂ → ℂ :=
  affineMap base ((2 * apexX - base) / √3) 0 (2 * apexY / √3) 0

theorem triangleMap_vertices (base apexX apexY : ℝ) :
    triangleMap base apexX apexY 0 = 0 ∧
    triangleMap base apexX apexY 1 = ⟨base, 0⟩ ∧
    triangleMap base apexX apexY ⟨1 / 2, √3 / 2⟩ = ⟨apexX, apexY⟩ := by
  have hs : √(3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  simp only [triangleMap, affineMap, Complex.zero_re, Complex.zero_im,
    Complex.one_re, Complex.one_im, mul_zero, zero_mul, add_zero, zero_add]
  constructor
  · rfl
  constructor
  · simp
  · apply Complex.ext <;> simp only
    · field_simp
      ring
    · field_simp

theorem triangleMap_injective (base apexX apexY : ℝ)
    (hbase : base ≠ 0) (hheight : apexY ≠ 0) :
    Function.Injective (triangleMap base apexX apexY) := by
  apply affineMap_injective
  have hs : √(3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  simp only [mul_zero, sub_zero]
  exact mul_ne_zero hbase (div_ne_zero (mul_ne_zero (by norm_num) hheight) hs)

end Tessella.Exact.PeriodicSpec
