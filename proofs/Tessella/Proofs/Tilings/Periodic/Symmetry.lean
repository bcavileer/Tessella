module

public import Tessella.Exact.Tilings.Periodic.Certificates.Symmetry
public import Tessella.Proofs.Tilings.Periodic.VertexConfig
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic.LinearCombination

/-!
# Euclidean soundness of exact periodic symmetry certificates
-/

public section

namespace Tessella.Exact.PeriodicSpec

variable {d : Int}

@[expose] noncomputable def LinearMotion.linearNumerator (f : LinearMotion d) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨f.xx.toReal * z.re + f.xy.toReal * z.im,
    f.yx.toReal * z.re + f.yy.toReal * z.im⟩
  map_add' z w := by
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im] <;> ring
  map_smul' s z := by
    apply Complex.ext <;> simp <;> ring

theorem LinearMotion.linearNumerator_normSq (f : LinearMotion d) (hd : 0 ≤ d)
    (horth : f.orthogonalCheck = true) (z : ℂ) :
    Complex.normSq (f.linearNumerator z) =
      (f.denominator : ℝ) ^ 2 * Complex.normSq z := by
  simp only [LinearMotion.orthogonalCheck, Bool.and_eq_true, bne_iff_ne,
    beq_iff_eq] at horth
  obtain ⟨⟨⟨_, hxx⟩, hyy⟩, hxy⟩ := horth
  have hx := congrArg QuadraticInt.toReal hxx
  have hy := congrArg QuadraticInt.toReal hyy
  have hcross := congrArg QuadraticInt.toReal hxy
  change (QuadraticInt.add (QuadraticInt.mul f.xx f.xx)
    (QuadraticInt.mul f.yx f.yx)).toReal = _ at hx
  change (QuadraticInt.add (QuadraticInt.mul f.xy f.xy)
    (QuadraticInt.mul f.yy f.yy)).toReal = _ at hy
  change (QuadraticInt.add (QuadraticInt.mul f.xx f.xy)
    (QuadraticInt.mul f.yx f.yy)).toReal = _ at hcross
  simp only [QuadraticInt.toReal_add, QuadraticInt.toReal_mul hd,
    QuadraticInt.toReal_ofInt, Int.cast_mul, QuadraticInt.toReal_zero] at hx hy hcross
  simp only [LinearMotion.linearNumerator, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.normSq_apply]
  linear_combination z.re ^ 2 * hx + z.im ^ 2 * hy + 2 * z.re * z.im * hcross

@[expose] noncomputable def LinearMotion.normalizedLinear (f : LinearMotion d) : ℂ →ₗ[ℝ] ℂ :=
  (f.denominator : ℝ)⁻¹ • f.linearNumerator

theorem LinearMotion.normalizedLinear_normSq (f : LinearMotion d) (hd : 0 ≤ d)
    (horth : f.orthogonalCheck = true) (z : ℂ) :
    Complex.normSq (f.normalizedLinear z) = Complex.normSq z := by
  have hn : f.denominator ≠ 0 := by
    simp only [LinearMotion.orthogonalCheck, Bool.and_eq_true, bne_iff_ne,
      beq_iff_eq] at horth
    exact horth.1.1.1
  have hnR : (f.denominator : ℝ) ≠ 0 := by exact_mod_cast hn
  change Complex.normSq ((f.denominator : ℝ)⁻¹ • f.linearNumerator z) = _
  have hs := scale_normSq_sub (f.denominator : ℝ)⁻¹ (f.linearNumerator z) 0
  simp only [smul_zero, sub_zero] at hs
  rw [hs, f.linearNumerator_normSq hd horth]
  field_simp

@[expose] noncomputable def LinearMotion.toLinearIsometry (f : LinearMotion d) (hd : 0 ≤ d)
    (horth : f.orthogonalCheck = true) : ℂ →ₗᵢ[ℝ] ℂ :=
  { f.normalizedLinear with
    norm_map' := by
      intro z
      have h := f.normalizedLinear_normSq hd horth z
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
      nlinarith [norm_nonneg (f.normalizedLinear z), norm_nonneg z] }

@[expose] noncomputable def ExactIsometry.toAffineIsometry (f : ExactIsometry d) (hd : 0 ≤ d)
    (horth : f.toLinearMotion.orthogonalCheck = true) : ℂ ≃ᵃⁱ[ℝ] ℂ :=
  let g := f.toLinearMotion.toLinearIsometry hd horth
  let e := LinearIsometryEquiv.ofSurjective g
    (LinearMap.surjective_of_injective (f := g.toLinearMap) g.injective)
  e.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ ℂ
      (PointQ.toComplex (f.denominator : ℝ)⁻¹ f.offset))

theorem ExactIsometry.toAffineIsometry_apply (f : ExactIsometry d) (hd : 0 ≤ d)
    (horth : f.toLinearMotion.orthogonalCheck = true) (z : ℂ) :
    f.toAffineIsometry hd horth z =
      PointQ.toComplex (f.denominator : ℝ)⁻¹ f.offset +
        f.toLinearMotion.normalizedLinear z := rfl

private theorem pointToComplex_smul (s : ℝ) (p : PointQ d) :
    PointQ.toComplex s p = s • PointQ.toComplex 1 p := by
  apply Complex.ext <;> simp [PointQ.toComplex]

theorem pointToComplex_scale (s : ℝ) (n : Int) (p : PointQ d) :
    PointQ.toComplex s (p.scale n) = (s * (n : ℝ)) • PointQ.toComplex 1 p := by
  apply Complex.ext <;>
    simp [PointQ.toComplex, PointQ.scale, QuadraticInt.scale,
      QuadraticInt.toReal, Int.cast_mul] <;> ring

theorem LinearMotion.linearNumerator_toComplex (f : LinearMotion d)
    (hd : 0 ≤ d) (p : PointQ d) :
    f.linearNumerator (PointQ.toComplex 1 p) = PointQ.toComplex 1 (f.numerator p) := by
  have hm (x y : QuadraticInt d) : (x * y).toReal = x.toReal * y.toReal := by
    change (QuadraticInt.mul x y).toReal = _
    exact QuadraticInt.toReal_mul hd x y
  have ha (x y : QuadraticInt d) : (x + y).toReal = x.toReal + y.toReal := by
    change (QuadraticInt.add x y).toReal = _
    exact QuadraticInt.toReal_add x y
  apply Complex.ext <;>
    simp [LinearMotion.linearNumerator, LinearMotion.numerator, PointQ.toComplex, ha, hm]

theorem ExactIsometry.toAffineIsometry_toComplex (f : ExactIsometry d) (hd : 0 ≤ d)
    (horth : f.toLinearMotion.orthogonalCheck = true) (p : PointQ d) :
    f.toAffineIsometry hd horth (PointQ.toComplex 1 p) =
      PointQ.toComplex (f.denominator : ℝ)⁻¹ (f.numerator p) := by
  rw [f.toAffineIsometry_apply hd horth, ExactIsometry.numerator, PointQ.toComplex_add]
  simp only [LinearMotion.normalizedLinear, LinearMap.smul_apply,
    f.toLinearMotion.linearNumerator_toComplex hd, ← pointToComplex_smul]
  exact add_comm _ _

theorem ExactIsometry.checkedPoint_image (f : ExactIsometry d) (hd : 0 ≤ d)
    (horth : f.toLinearMotion.orthogonalCheck = true) (p q : PointQ d)
    (hpoint : f.numerator p = q.scale f.denominator) :
    f.toAffineIsometry hd horth (PointQ.toComplex 1 p) = PointQ.toComplex 1 q := by
  have hn : f.denominator ≠ 0 := by
    simp only [LinearMotion.orthogonalCheck, Bool.and_eq_true, bne_iff_ne,
      beq_iff_eq] at horth
    exact horth.1.1.1
  have hnR : (f.denominator : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [f.toAffineIsometry_toComplex hd horth, hpoint, pointToComplex_scale]
  simp [hnR]

theorem ExactIsometry.toAffineIsometry_add (f : ExactIsometry d) (hd : 0 ≤ d)
    (horth : f.toLinearMotion.orthogonalCheck = true) (z w : ℂ) :
    f.toAffineIsometry hd horth (z + w) =
      f.toAffineIsometry hd horth z + f.toLinearMotion.normalizedLinear w := by
  rw [f.toAffineIsometry_apply, map_add, f.toAffineIsometry_apply]
  exact (add_assoc _ _ _).symm

theorem cellOffset_toComplex (spec : PeriodicSpec d) (i j : Int) :
    PointQ.toComplex 1 (spec.cellOffset i j) =
      (i : ℝ) • PointQ.toComplex 1 spec.latticeU +
        (j : ℝ) • PointQ.toComplex 1 spec.latticeV := by
  simp only [cellOffset, PointQ.toComplex_add, pointToComplex_scale, one_mul]

private theorem normalizedLinear_checkedPoint (f : LinearMotion d) (hd : 0 ≤ d)
    (horth : f.orthogonalCheck = true) (p q : PointQ d)
    (hp : f.numerator p = q.scale f.denominator) :
    f.normalizedLinear (PointQ.toComplex 1 p) = PointQ.toComplex 1 q := by
  have hn : f.denominator ≠ 0 := by
    simp only [LinearMotion.orthogonalCheck, Bool.and_eq_true, bne_iff_ne,
      beq_iff_eq] at horth
    exact horth.1.1.1
  have hnR : (f.denominator : ℝ) ≠ 0 := by exact_mod_cast hn
  change (f.denominator : ℝ)⁻¹ • f.linearNumerator (PointQ.toComplex 1 p) = _
  rw [f.linearNumerator_toComplex hd, ← pointToComplex_smul, hp, pointToComplex_scale]
  simp [hnR]

/-- An exact symmetry certificate, whose data are independently checked
without trusting the witness generator. -/
structure SpecSymmetry (spec : PeriodicSpec d) where
  axes : CoordinateAxes
  certificate : MotionCertificate d
  checked : spec.motionCertificateCheck axes certificate = true

theorem SpecSymmetry.orthogonalCheck {spec : PeriodicSpec d} (symmetry : SpecSymmetry spec) :
    symmetry.certificate.motion.toLinearMotion.orthogonalCheck = true := by
  have h := symmetry.checked
  simp only [motionCertificateCheck, latticeMotionCheck, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    Bool.or_eq_true] at h
  exact h.1.1.1.1.1.1.2

@[expose] noncomputable def SpecSymmetry.toIsometry {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) (hd : 0 ≤ d) : ℂ ≃ᵃⁱ[ℝ] ℂ :=
  symmetry.certificate.motion.toAffineIsometry hd symmetry.orthogonalCheck

theorem SpecSymmetry.toIsometry_add {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) (hd : 0 ≤ d) (z w : ℂ) :
    symmetry.toIsometry hd (z + w) = symmetry.toIsometry hd z +
      symmetry.certificate.motion.toLinearMotion.normalizedLinear w :=
  symmetry.certificate.motion.toAffineIsometry_add hd symmetry.orthogonalCheck z w

@[expose] def SpecSymmetry.tileImage {spec : PeriodicSpec d} (symmetry : SpecSymmetry spec)
    (t : Fin spec.cellTiles.size) : TileImage :=
  symmetry.certificate.images[t.val]!

theorem SpecSymmetry.tileImage_check {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) (t : Fin spec.cellTiles.size) :
    spec.tileImageCheck symmetry.certificate.motion t.val (symmetry.tileImage t) = true := by
  have h := symmetry.checked
  simp only [motionCertificateCheck, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq, decide_eq_true_eq] at h
  exact h.1.2 t.val t.isLt

@[expose] def SpecSymmetry.tileFunction {spec : PeriodicSpec d} (symmetry : SpecSymmetry spec)
    (t : Fin spec.cellTiles.size) : Fin spec.cellTiles.size :=
  ⟨(symmetry.tileImage t).tile, by
    have h := symmetry.tileImage_check t
    simp only [tileImageCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true] at h
    exact h.1.1.1.1.1⟩

theorem SpecSymmetry.tileFunction_surjective {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) : Function.Surjective symmetry.tileFunction := by
  intro t
  have h := symmetry.checked
  simp only [motionCertificateCheck, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq, decide_eq_true_eq] at h
  have hm : t.val ∈ symmetry.certificate.images.toList.map (·.tile) :=
    h.2.mem_iff.mpr (List.mem_range.mpr t.isLt)
  obtain ⟨image, hi, ht⟩ := List.mem_map.mp hm
  obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp hi
  have hbound : k < spec.cellTiles.size := by simpa [h.1.1.2] using hk
  refine ⟨⟨k, hbound⟩, ?_⟩
  apply Fin.ext
  change symmetry.certificate.images[k]!.tile = t.val
  rw [← Array.getElem!_toList]
  rw [getElem!_pos symmetry.certificate.images.toList k hk, hki]
  exact ht

@[expose] noncomputable def SpecSymmetry.tileEquiv {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) : Fin spec.cellTiles.size ≃ Fin spec.cellTiles.size :=
  Equiv.ofBijective symmetry.tileFunction
    ⟨Finite.injective_iff_surjective.mpr symmetry.tileFunction_surjective,
      symmetry.tileFunction_surjective⟩

@[expose] def integerLatticeEquiv (u v : Int × Int) (hdet : u.1 * v.2 - v.1 * u.2 = 1 ∨
    u.1 * v.2 - v.1 * u.2 = -1) : (Int × Int) ≃ (Int × Int) := by
  let det := u.1 * v.2 - v.1 * u.2
  have hs : det ^ 2 = 1 := by rcases hdet with h | h <;> simp [det, h]
  exact
    { toFun := fun p => (u.1 * p.1 + v.1 * p.2, u.2 * p.1 + v.2 * p.2)
      invFun := fun p => (det * (v.2 * p.1 - v.1 * p.2),
        det * (u.1 * p.2 - u.2 * p.1))
      left_inv := by
        intro p
        apply Prod.ext <;> dsimp [det] at hs ⊢
        · linear_combination p.1 * hs
        · linear_combination p.2 * hs
      right_inv := by
        intro p
        apply Prod.ext <;> dsimp [det] at hs ⊢
        · linear_combination p.1 * hs
        · linear_combination p.2 * hs }

@[expose] noncomputable def SpecSymmetry.latticeEquiv {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) : (Int × Int) ≃ (Int × Int) :=
  let uv := spec.latticeImages symmetry.axes symmetry.certificate.motion.toLinearMotion
  integerLatticeEquiv uv.1 uv.2 (by
    have h := symmetry.checked
    simp only [motionCertificateCheck, latticeMotionCheck, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
      Bool.or_eq_true] at h
    exact h.1.1.1.2)

theorem SpecSymmetry.latticeEquiv_apply {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) (i j : Int) :
    let uv := spec.latticeImages symmetry.axes symmetry.certificate.motion.toLinearMotion
    symmetry.latticeEquiv (i, j) =
      (uv.1.1 * i + uv.2.1 * j, uv.1.2 * i + uv.2.2 * j) := rfl

theorem SpecSymmetry.linear_cellOffset {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) (hd : 0 ≤ d) (i j : Int) :
    symmetry.certificate.motion.toLinearMotion.normalizedLinear
        (PointQ.toComplex 1 (spec.cellOffset i j)) =
      PointQ.toComplex 1 (spec.cellOffset (symmetry.latticeEquiv (i, j)).1
        (symmetry.latticeEquiv (i, j)).2) := by
  let f := symmetry.certificate.motion.toLinearMotion
  let uv := spec.latticeImages symmetry.axes f
  have h := symmetry.checked
  simp only [motionCertificateCheck, latticeMotionCheck, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Bool.or_eq_true] at h
  have hu := normalizedLinear_checkedPoint f hd symmetry.orthogonalCheck
    spec.latticeU (spec.cellOffset uv.1.1 uv.1.2) h.1.1.1.1.1.2
  have hv := normalizedLinear_checkedPoint f hd symmetry.orthogonalCheck
    spec.latticeV (spec.cellOffset uv.2.1 uv.2.2) h.1.1.1.1.2
  dsimp [f, uv] at hu hv
  rw [symmetry.latticeEquiv_apply]
  simp only [cellOffset_toComplex, map_add, map_smul, hu, hv]
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Int.cast_add, Int.cast_mul] <;> ring

theorem SpecSymmetry.baseVertex_image {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) (hd : 0 ≤ d)
    (t : Fin spec.cellTiles.size) (k : Nat)
    (hk : k < spec.cellTiles[t.val]!.vertices.size) :
    let image := symmetry.tileImage t
    symmetry.toIsometry hd (PointQ.toComplex 1 spec.cellTiles[t.val]!.vertices[k]!) =
      PointQ.toComplex 1 (spec.cellTiles[image.tile]!.vertices[
        image.vertexIndex spec.cellTiles[image.tile]!.vertices.size k]! +
          spec.cellOffset image.i image.j) := by
  have h := symmetry.tileImage_check t
  simp only [tileImageCheck, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq, decide_eq_true_eq] at h
  exact symmetry.certificate.motion.checkedPoint_image hd symmetry.orthogonalCheck _ _
    (h.2 k hk)

theorem SpecSymmetry.vertex_image {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) (hd : 0 ≤ d) (i j : Int)
    (t : Fin spec.cellTiles.size) (k : Nat)
    (hk : k < spec.cellTiles[t.val]!.vertices.size) :
    let image := symmetry.tileImage t
    let ij := symmetry.latticeEquiv (i, j)
    symmetry.toIsometry hd (PointQ.toComplex 1
        (spec.cellTiles[t.val]!.vertices[k]! + spec.cellOffset i j)) =
      PointQ.toComplex 1 (spec.cellTiles[image.tile]!.vertices[
        image.vertexIndex spec.cellTiles[image.tile]!.vertices.size k]! +
          spec.cellOffset (ij.1 + image.i) (ij.2 + image.j)) := by
  dsimp only
  rw [PointQ.toComplex_add, symmetry.toIsometry_add,
    symmetry.baseVertex_image hd t k hk, symmetry.linear_cellOffset hd,
    cellOffset_add, PointQ.toComplex_add, PointQ.toComplex_add]
  simp only [PointQ.toComplex_add]
  abel

/-- The lattice action and tile permutation induce a bijection of all
infinite tile indices, including the individual base-tile translation offsets. -/
@[expose] noncomputable def SpecSymmetry.indexEquiv {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) :
    ((Int × Int) × Fin spec.cellTiles.size) ≃ ((Int × Int) × Fin spec.cellTiles.size) :=
  let e := symmetry.latticeEquiv
  let t := symmetry.tileEquiv
  let offset := fun s => ((symmetry.tileImage s).i, (symmetry.tileImage s).j)
  { toFun := fun p => (e p.1 + offset p.2, t p.2)
    invFun := fun p => (e.symm (p.1 - offset (t.symm p.2)), t.symm p.2)
    left_inv := by
      intro p
      apply Prod.ext <;> simp
    right_inv := by
      intro p
      apply Prod.ext <;> simp }

@[expose] noncomputable def periodicVertexSet (spec : PeriodicSpec d)
    (index : (Int × Int) × Fin spec.cellTiles.size) : Set ℂ :=
  {z | ∃ k, k < spec.cellTiles[index.2.val]!.vertices.size ∧
    z = PointQ.toComplex 1 (spec.cellTiles[index.2.val]!.vertices[k]! +
      spec.cellOffset index.1.1 index.1.2)}

private theorem actualVertex (spec : PeriodicSpec d) (i j : Int) (t k : Nat)
    (hk : k < spec.cellTiles[t]!.vertices.size) :
    (spec.tileAt i j t).vertices[k]! =
      spec.cellTiles[t]!.vertices[k]! + spec.cellOffset i j := by
  change (spec.cellTiles[t]!.vertices.map (fun p => p + spec.cellOffset i j))[k]! = _
  rw [getElem!_pos (spec.cellTiles[t]!.vertices.map (fun p => p + spec.cellOffset i j))
    k (by simpa using hk), Array.getElem_map,
    getElem!_pos spec.cellTiles[t]!.vertices k hk]

theorem periodicVertexSet_eq_actual (spec : PeriodicSpec d)
    (index : (Int × Int) × Fin spec.cellTiles.size) :
    spec.periodicVertexSet index =
      {z | ∃ k, k < (spec.tileAt index.1.1 index.1.2 index.2.val).vertices.size ∧
        z = PointQ.toComplex 1
          (spec.tileAt index.1.1 index.1.2 index.2.val).vertices[k]!} := by
  ext z
  constructor
  · rintro ⟨k, hk, hz⟩
    refine ⟨k, by simpa [tileAt, translatePeriodicTile] using hk, ?_⟩
    rw [actualVertex spec index.1.1 index.1.2 index.2.val k hk]
    exact hz
  · rintro ⟨k, hk, hz⟩
    have hk₀ : k < spec.cellTiles[index.2.val]!.vertices.size := by
      simpa [tileAt, translatePeriodicTile] using hk
    refine ⟨k, hk₀, ?_⟩
    rw [actualVertex spec index.1.1 index.1.2 index.2.val k hk₀] at hz
    exact hz

theorem SpecSymmetry.vertexSet_image {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) (hd : 0 ≤ d)
    (index : (Int × Int) × Fin spec.cellTiles.size) :
    symmetry.toIsometry hd '' spec.periodicVertexSet index =
      spec.periodicVertexSet (symmetry.indexEquiv index) := by
  let image := symmetry.tileImage index.2
  let ij := symmetry.latticeEquiv index.1
  let n := spec.cellTiles[index.2.val]!.vertices.size
  let m := spec.cellTiles[image.tile]!.vertices.size
  have h := symmetry.tileImage_check index.2
  simp only [tileImageCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq] at h
  have hperm : ((List.range n).map (image.vertexIndex m)).Perm (List.range m) := h.1.2
  have hvertex (k : Nat) (hk : k < n) :
      symmetry.toIsometry hd (PointQ.toComplex 1
          (spec.cellTiles[index.2.val]!.vertices[k]! +
            spec.cellOffset index.1.1 index.1.2)) =
        PointQ.toComplex 1 (spec.cellTiles[image.tile]!.vertices[image.vertexIndex m k]! +
          spec.cellOffset (ij.1 + image.i) (ij.2 + image.j)) :=
    symmetry.vertex_image hd index.1.1 index.1.2 index.2 k hk
  change symmetry.toIsometry hd ''
      {z | ∃ k, k < n ∧ z = PointQ.toComplex 1
        (spec.cellTiles[index.2.val]!.vertices[k]! +
          spec.cellOffset index.1.1 index.1.2)} =
    {z | ∃ k, k < m ∧ z = PointQ.toComplex 1
      (spec.cellTiles[image.tile]!.vertices[k]! +
        spec.cellOffset (ij.1 + image.i) (ij.2 + image.j))}
  ext z
  constructor
  · rintro ⟨w, ⟨k, hk, rfl⟩, hz⟩
    have hkm : image.vertexIndex m k < m :=
      List.mem_range.mp (hperm.mem_iff.mp
        (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    exact ⟨image.vertexIndex m k, hkm, hz.symm.trans (hvertex k hk)⟩
  · rintro ⟨k, hk, hz⟩
    obtain ⟨l, hl, hindex⟩ := List.mem_map.mp
      (hperm.mem_iff.mpr (List.mem_range.mpr hk))
    have hln : l < n := List.mem_range.mp hl
    refine ⟨PointQ.toComplex 1 (spec.cellTiles[index.2.val]!.vertices[l]! +
      spec.cellOffset index.1.1 index.1.2), ⟨l, hln, rfl⟩, ?_⟩
    rw [hvertex l hln, hindex]
    exact hz.symm

@[expose] noncomputable def periodicPolygon (spec : PeriodicSpec d)
    (index : (Int × Int) × Fin spec.cellTiles.size) : Set ℂ :=
  convexHull ℝ (spec.periodicVertexSet index)

/-- Certified symmetries act bijectively on the actual vertex hulls of the
infinite periodic tiling. -/
theorem SpecSymmetry.polygon_image {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) (hd : 0 ≤ d)
    (index : (Int × Int) × Fin spec.cellTiles.size) :
    symmetry.toIsometry hd '' spec.periodicPolygon index =
      spec.periodicPolygon (symmetry.indexEquiv index) := by
  have himage (s : Set ℂ) :
      symmetry.toIsometry hd '' convexHull ℝ s =
        convexHull ℝ (symmetry.toIsometry hd '' s) :=
    (symmetry.toIsometry hd).toAffineEquiv.toAffineMap.image_convexHull s
  rw [periodicPolygon, himage, symmetry.vertexSet_image]
  rfl

@[expose] def IsTilingSymmetry (spec : PeriodicSpec d) (h : ℂ ≃ᵃⁱ[ℝ] ℂ) : Prop :=
  ∃ e : ((Int × Int) × Fin spec.cellTiles.size) ≃
      ((Int × Int) × Fin spec.cellTiles.size),
    ∀ index, h '' spec.periodicPolygon index = spec.periodicPolygon (e index)

theorem SpecSymmetry.isTilingSymmetry {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) (hd : 0 ≤ d) :
    spec.IsTilingSymmetry (symmetry.toIsometry hd) :=
  ⟨symmetry.indexEquiv, symmetry.polygon_image hd⟩

theorem SpecSymmetry.toIsometry_linear {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) (hd : 0 ≤ d) :
    (symmetry.toIsometry hd).linearIsometryEquiv.toLinearMap =
      symmetry.certificate.motion.toLinearMotion.normalizedLinear := rfl

theorem IsTilingSymmetry.trans {spec : PeriodicSpec d} {h g : ℂ ≃ᵃⁱ[ℝ] ℂ}
    (hh : spec.IsTilingSymmetry h) (hg : spec.IsTilingSymmetry g) :
    spec.IsTilingSymmetry (h.trans g) := by
  obtain ⟨e, he⟩ := hh
  obtain ⟨f, hf⟩ := hg
  refine ⟨e.trans f, ?_⟩
  intro index
  change (fun z => g (h z)) '' spec.periodicPolygon index =
    spec.periodicPolygon (f (e index))
  rw [← Set.image_image, he, hf]

theorem IsTilingSymmetry.symm {spec : PeriodicSpec d} {h : ℂ ≃ᵃⁱ[ℝ] ℂ}
    (hh : spec.IsTilingSymmetry h) : spec.IsTilingSymmetry h.symm := by
  obtain ⟨e, he⟩ := hh
  refine ⟨e.symm, ?_⟩
  intro index
  have hp := congrArg (fun s => h.symm '' s) (he (e.symm index))
  simpa [Set.image_image] using hp.symm

@[expose] def tilingSymmetryGroup (spec : PeriodicSpec d) : Subgroup (ℂ ≃ᵃⁱ[ℝ] ℂ) where
  carrier := {h | spec.IsTilingSymmetry h}
  one_mem' := by
    refine ⟨Equiv.refl _, ?_⟩
    intro index
    simp
  mul_mem' hh hg := hg.trans hh
  inv_mem' hh := hh.symm

@[expose] noncomputable def latticeTranslation (spec : PeriodicSpec d) (i j : Int) : ℂ ≃ᵃⁱ[ℝ] ℂ :=
  AffineIsometryEquiv.constVAdd ℝ ℂ (PointQ.toComplex 1 (spec.cellOffset i j))

theorem latticeTranslation_apply (spec : PeriodicSpec d) (i j : Int) (z : ℂ) :
    spec.latticeTranslation i j z = PointQ.toComplex 1 (spec.cellOffset i j) + z := rfl

theorem latticeTranslation_isTilingSymmetry (spec : PeriodicSpec d) (i j : Int) :
    spec.IsTilingSymmetry (spec.latticeTranslation i j) := by
  let e := Equiv.prodCongr (Equiv.addRight (i, j)) (Equiv.refl (Fin spec.cellTiles.size))
  refine ⟨e, ?_⟩
  intro index
  have hpoint (k : Nat) :
      spec.latticeTranslation i j (PointQ.toComplex 1
          (spec.cellTiles[index.2.val]!.vertices[k]! + spec.cellOffset index.1.1 index.1.2)) =
        PointQ.toComplex 1 (spec.cellTiles[index.2.val]!.vertices[k]! +
          spec.cellOffset (index.1.1 + i) (index.1.2 + j)) := by
    rw [latticeTranslation_apply, cellOffset_add]
    simp only [PointQ.toComplex_add]
    abel
  have hset : spec.latticeTranslation i j '' spec.periodicVertexSet index =
      spec.periodicVertexSet (e index) := by
    ext z
    change (∃ w, (∃ k, k < spec.cellTiles[index.2.val]!.vertices.size ∧
      w = PointQ.toComplex 1 (spec.cellTiles[index.2.val]!.vertices[k]! +
        spec.cellOffset index.1.1 index.1.2)) ∧ spec.latticeTranslation i j w = z) ↔
      ∃ k, k < spec.cellTiles[index.2.val]!.vertices.size ∧
        z = PointQ.toComplex 1 (spec.cellTiles[index.2.val]!.vertices[k]! +
          spec.cellOffset (index.1.1 + i) (index.1.2 + j))
    constructor
    · rintro ⟨w, ⟨k, hk, rfl⟩, hz⟩
      exact ⟨k, hk, hz.symm.trans (hpoint k)⟩
    · rintro ⟨k, hk, hz⟩
      exact ⟨_, ⟨k, hk, rfl⟩, (hpoint k).trans hz.symm⟩
  have hh : spec.latticeTranslation i j '' convexHull ℝ (spec.periodicVertexSet index) =
      convexHull ℝ (spec.latticeTranslation i j '' spec.periodicVertexSet index) :=
    (spec.latticeTranslation i j).toAffineEquiv.toAffineMap.image_convexHull _
  exact hh.trans (congrArg (convexHull ℝ) hset)

@[expose] def certifiedSymmetryGenerators (spec : PeriodicSpec d) (hd : 0 ≤ d)
    (axes : CoordinateAxes) (certificates : List (MotionCertificate d)) :
    Set (ℂ ≃ᵃⁱ[ℝ] ℂ) :=
  {h | (∃ i j, h = spec.latticeTranslation i j) ∨
    ∃ symmetry : SpecSymmetry spec, symmetry.axes = axes ∧
      symmetry.certificate ∈ certificates ∧ h = symmetry.toIsometry hd}

@[expose] noncomputable def generatedSymmetryGroup (spec : PeriodicSpec d) (hd : 0 ≤ d)
    (axes : CoordinateAxes) (certificates : List (MotionCertificate d)) :
    Subgroup (ℂ ≃ᵃⁱ[ℝ] ℂ) :=
  Subgroup.closure (spec.certifiedSymmetryGenerators hd axes certificates)

theorem generatedSymmetryGroup_preserves_polygons (spec : PeriodicSpec d) (hd : 0 ≤ d)
    (axes : CoordinateAxes) (certificates : List (MotionCertificate d)) :
    spec.generatedSymmetryGroup hd axes certificates ≤ spec.tilingSymmetryGroup := by
  apply (Subgroup.closure_le spec.tilingSymmetryGroup).mpr
  rintro h (⟨i, j, rfl⟩ | ⟨symmetry, _, _, rfl⟩)
  · exact spec.latticeTranslation_isTilingSymmetry i j
  · exact symmetry.isTilingSymmetry hd

theorem latticeTranslation_mem_generatedSymmetryGroup (spec : PeriodicSpec d) (hd : 0 ≤ d)
    (axes : CoordinateAxes) (certificates : List (MotionCertificate d)) (i j : Int) :
    spec.latticeTranslation i j ∈ spec.generatedSymmetryGroup hd axes certificates :=
  Subgroup.subset_closure (Or.inl ⟨i, j, rfl⟩)

theorem SpecSymmetry.mem_generatedSymmetryGroup {spec : PeriodicSpec d}
    (symmetry : SpecSymmetry spec) (hd : 0 ≤ d)
    (certificates : List (MotionCertificate d)) (hc : symmetry.certificate ∈ certificates) :
    symmetry.toIsometry hd ∈ spec.generatedSymmetryGroup hd symmetry.axes certificates :=
  Subgroup.subset_closure (Or.inr ⟨symmetry, rfl, hc, rfl⟩)

@[expose] noncomputable def generatedSymmetryRepresentation (spec : PeriodicSpec d) (hd : 0 ≤ d)
    (axes : CoordinateAxes) (certificates : List (MotionCertificate d)) :
    spec.generatedSymmetryGroup hd axes certificates →* Equiv.Perm ℂ where
  toFun h := h.val.toAffineEquiv.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

theorem generatedSymmetryRepresentation_injective (spec : PeriodicSpec d) (hd : 0 ≤ d)
    (axes : CoordinateAxes) (certificates : List (MotionCertificate d)) :
    Function.Injective (spec.generatedSymmetryRepresentation hd axes certificates) := by
  intro h g heq
  apply Subtype.ext
  apply AffineIsometryEquiv.ext
  intro z
  exact congrArg (fun f : Equiv.Perm ℂ => f z) heq

def IsTilingVertex (spec : PeriodicSpec d) (z : ℂ) : Prop :=
  ∃ index, z ∈ spec.periodicVertexSet index

def VertexTransitive (spec : PeriodicSpec d) : Prop :=
  ∀ p q, spec.IsTilingVertex p → spec.IsTilingVertex q →
    ∃ h : ℂ ≃ᵃⁱ[ℝ] ℂ, spec.IsTilingSymmetry h ∧ h p = q

theorem vertexOrbitCheck_reference_sound (spec : PeriodicSpec d) (hd : 0 ≤ d)
    (axes : CoordinateAxes) (certificates : List (MotionCertificate d))
    (hcheck : spec.vertexOrbitCheck axes certificates = true) :
    ∀ t, t < spec.cellTiles.size → ∀ k, k < spec.cellTiles[t]!.vertices.size →
      ∃ h : ℂ ≃ᵃⁱ[ℝ] ℂ, spec.IsTilingSymmetry h ∧
        h (PointQ.toComplex 1 spec.cellTiles[0]!.vertices[0]!) =
          PointQ.toComplex 1 spec.cellTiles[t]!.vertices[k]! := by
  simp only [vertexOrbitCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, beq_iff_eq, decide_eq_true_eq] at hcheck
  intro t ht k hk
  obtain ⟨certificate, hc, hpoint⟩ := hcheck.2 t ht k hk
  let symmetry : SpecSymmetry spec := ⟨axes, certificate, hcheck.1.2 certificate hc⟩
  let f := certificate.motion
  let ref := spec.cellTiles[0]!.vertices[0]!
  let target := spec.cellTiles[t]!.vertices[k]!
  let ij := spec.candidateCell axes target (dividePoint (f.numerator ref) f.denominator)
  have hnum : f.numerator ref + (spec.cellOffset ij.1 ij.2).scale f.denominator =
      target.scale f.denominator := hpoint
  have horth := symmetry.orthogonalCheck
  have hn : f.denominator ≠ 0 := by
    simp only [LinearMotion.orthogonalCheck, Bool.and_eq_true, bne_iff_ne,
      beq_iff_eq] at horth
    exact horth.1.1.1
  have hnR : (f.denominator : ℝ) ≠ 0 := by exact_mod_cast hn
  have himage := congrArg (PointQ.toComplex (f.denominator : ℝ)⁻¹) hnum
  rw [PointQ.toComplex_add, pointToComplex_scale, pointToComplex_scale] at himage
  simp only [inv_mul_cancel₀ hnR, one_smul] at himage
  refine ⟨(symmetry.toIsometry hd).trans (spec.latticeTranslation ij.1 ij.2),
    symmetry.isTilingSymmetry hd |>.trans (spec.latticeTranslation_isTilingSymmetry ij.1 ij.2),
    ?_⟩
  change spec.latticeTranslation ij.1 ij.2 (f.toAffineIsometry hd symmetry.orthogonalCheck
    (PointQ.toComplex 1 ref)) = PointQ.toComplex 1 target
  rw [latticeTranslation_apply, f.toAffineIsometry_toComplex]
  exact (add_comm _ _).trans himage

theorem vertexOrbitCheck_sound (spec : PeriodicSpec d) (hd : 0 ≤ d)
    (axes : CoordinateAxes) (certificates : List (MotionCertificate d))
    (hcheck : spec.vertexOrbitCheck axes certificates = true) :
    spec.VertexTransitive := by
  have hreference := spec.vertexOrbitCheck_reference_sound hd axes certificates hcheck
  have hall (z : ℂ) (hz : spec.IsTilingVertex z) :
      ∃ h : ℂ ≃ᵃⁱ[ℝ] ℂ, spec.IsTilingSymmetry h ∧
        h (PointQ.toComplex 1 spec.cellTiles[0]!.vertices[0]!) = z := by
    obtain ⟨index, k, hk, hz⟩ := hz
    obtain ⟨h, hh, hp⟩ := hreference index.2.val index.2.isLt k hk
    refine ⟨h.trans (spec.latticeTranslation index.1.1 index.1.2),
      hh.trans (spec.latticeTranslation_isTilingSymmetry index.1.1 index.1.2), ?_⟩
    change spec.latticeTranslation index.1.1 index.1.2
      (h (PointQ.toComplex 1 spec.cellTiles[0]!.vertices[0]!)) = z
    rw [hp, latticeTranslation_apply]
    rw [PointQ.toComplex_add] at hz
    exact (add_comm _ _).trans hz.symm
  intro p q hp hq
  obtain ⟨h, hh, hpoint⟩ := hall p hp
  obtain ⟨g, hg, gpoint⟩ := hall q hq
  refine ⟨h.symm.trans g, hh.symm.trans hg, ?_⟩
  change g (h.symm p) = q
  rw [← hpoint, h.symm_apply_apply, gpoint]

end Tessella.Exact.PeriodicSpec

namespace Tessella.Exact

theorem square_vertex_transitive : squareSpec.VertexTransitive :=
  squareSpec.vertexOrbitCheck_sound (by decide) (0, 2) _ square_vertex_orbit_check

theorem truncatedSquare_vertex_transitive : truncatedSquareSpec.VertexTransitive :=
  truncatedSquareSpec.vertexOrbitCheck_sound (by decide) (0, 2) _ truncatedSquare_vertex_orbit_check

theorem triangular_vertex_transitive : triangularSpec.VertexTransitive :=
  triangularSpec.vertexOrbitCheck_sound (by decide) (0, 3) _ triangular_vertex_orbit_check

theorem hexagonal_vertex_transitive : hexagonalSpec.VertexTransitive :=
  hexagonalSpec.vertexOrbitCheck_sound (by decide) (0, 3) _ hexagonal_vertex_orbit_check

theorem trihexagonal_vertex_transitive : trihexagonalSpec.VertexTransitive :=
  trihexagonalSpec.vertexOrbitCheck_sound (by decide) (0, 3) _ trihexagonal_vertex_orbit_check

theorem elongatedTriangular_vertex_transitive : elongatedTriangularSpec.VertexTransitive :=
  elongatedTriangularSpec.vertexOrbitCheck_sound (by decide) (0, 2) _
    elongatedTriangular_vertex_orbit_check

theorem truncatedHexagonal_vertex_transitive : truncatedHexagonalSpec.VertexTransitive :=
  truncatedHexagonalSpec.vertexOrbitCheck_sound (by decide) (0, 2) _
    truncatedHexagonal_vertex_orbit_check

theorem snubSquare_vertex_transitive : snubSquareSpec.VertexTransitive :=
  snubSquareSpec.vertexOrbitCheck_sound (by decide) (0, 2) _ snubSquare_vertex_orbit_check

theorem snubHexagonal_vertex_transitive : snubHexagonalSpec.VertexTransitive :=
  snubHexagonalSpec.vertexOrbitCheck_sound (by decide) (0, 3) _ snubHexagonal_vertex_orbit_check

theorem rhombitrihexagonal_vertex_transitive : rhombitrihexagonalSpec.VertexTransitive :=
  rhombitrihexagonalSpec.vertexOrbitCheck_sound (by decide) (0, 2) _
    rhombitrihexagonal_vertex_orbit_check

theorem truncatedTrihexagonal_vertex_transitive : truncatedTrihexagonalSpec.VertexTransitive :=
  truncatedTrihexagonalSpec.vertexOrbitCheck_sound (by decide) (0, 3) _
    truncatedTrihexagonal_vertex_orbit_check

end Tessella.Exact
