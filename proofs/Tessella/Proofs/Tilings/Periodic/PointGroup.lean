module

public import Tessella.Proofs.Tilings.Periodic.Symmetry
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.List.GetD

/-!
# Certified finite point-group representations

These are faithful actions of finite groups by real-linear maps, with each
element lifted by a checked affine symmetry of the infinite polygon family.
They do not assert exhaustiveness among all geometric symmetries.
-/

public section

namespace Tessella.Exact.PeriodicSpec

variable {d : Int}

theorem LinearMotion.comp_normalizedLinear (f g : LinearMotion d) (hd : 0 ≤ d) :
    (f.comp g).normalizedLinear = f.normalizedLinear * g.normalizedLinear := by
  have ha (x y : QuadraticInt d) : (x + y).toReal = x.toReal + y.toReal := by
    change (QuadraticInt.add x y).toReal = _
    exact QuadraticInt.toReal_add x y
  have hm (x y : QuadraticInt d) : (x * y).toReal = x.toReal * y.toReal := by
    change (QuadraticInt.mul x y).toReal = _
    exact QuadraticInt.toReal_mul hd x y
  ext z
  apply Complex.ext <;>
    simp [LinearMotion.normalizedLinear, LinearMotion.linearNumerator,
      LinearMotion.comp, ha, hm, Int.cast_mul, mul_inv_rev] <;> ring

theorem LinearMotion.identity_normalizedLinear :
    (LinearMotion.identity : LinearMotion d).normalizedLinear = 1 := by
  ext z
  apply Complex.ext <;>
    simp [LinearMotion.normalizedLinear, LinearMotion.linearNumerator,
      LinearMotion.identity, QuadraticInt.toReal_one, QuadraticInt.toReal_zero]

theorem LinearMotion.sameMap_sound (f g : LinearMotion d)
    (h : f.sameMap g = true) : f.normalizedLinear = g.normalizedLinear := by
  simp only [LinearMotion.sameMap, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hf, hg⟩, hxx⟩, hxy⟩, hyx⟩, hyy⟩ := h
  have hfR : (f.denominator : ℝ) ≠ 0 := by exact_mod_cast hf
  have hgR : (g.denominator : ℝ) ≠ 0 := by exact_mod_cast hg
  have hcoeff (a b : QuadraticInt d) (hab : a.scale g.denominator = b.scale f.denominator) :
      (f.denominator : ℝ)⁻¹ * a.toReal = (g.denominator : ℝ)⁻¹ * b.toReal := by
    have hr := congrArg QuadraticInt.toReal hab
    simp only [QuadraticInt.toReal_scale] at hr
    field_simp
    nlinarith
  have hxx' := hcoeff _ _ hxx
  have hxy' := hcoeff _ _ hxy
  have hyx' := hcoeff _ _ hyx
  have hyy' := hcoeff _ _ hyy
  ext z
  apply Complex.ext <;>
    simp [LinearMotion.normalizedLinear, LinearMotion.linearNumerator,
      mul_add, ← mul_assoc, hxx', hxy', hyx', hyy']

theorem LinearMotion.sameMap_complete (f g : LinearMotion d)
    (hinj : Function.Injective (QuadraticInt.toReal : QuadraticInt d → ℝ))
    (hf : f.denominator ≠ 0) (hg : g.denominator ≠ 0)
    (h : f.normalizedLinear = g.normalizedLinear) : f.sameMap g = true := by
  have hfR : (f.denominator : ℝ) ≠ 0 := by exact_mod_cast hf
  have hgR : (g.denominator : ℝ) ≠ 0 := by exact_mod_cast hg
  have hxx := congrArg (fun l : ℂ →ₗ[ℝ] ℂ => (l 1).re) h
  have hyx := congrArg (fun l : ℂ →ₗ[ℝ] ℂ => (l 1).im) h
  have hxy := congrArg (fun l : ℂ →ₗ[ℝ] ℂ => (l Complex.I).re) h
  have hyy := congrArg (fun l : ℂ →ₗ[ℝ] ℂ => (l Complex.I).im) h
  simp [LinearMotion.normalizedLinear, LinearMotion.linearNumerator] at hxx hyx hxy hyy
  have hcoeff (a b : QuadraticInt d)
      (hab : (f.denominator : ℝ)⁻¹ * a.toReal = (g.denominator : ℝ)⁻¹ * b.toReal) :
      a.scale g.denominator = b.scale f.denominator := by
    apply hinj
    simp only [QuadraticInt.toReal_scale]
    field_simp at hab
    nlinarith
  simp only [LinearMotion.sameMap, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨hf, hg⟩, hcoeff _ _ hxx⟩, hcoeff _ _ hxy⟩,
    hcoeff _ _ hyx⟩, hcoeff _ _ hyy⟩

@[expose] noncomputable def ExactIsometry.normalizedApply (f : ExactIsometry d) (z : ℂ) : ℂ :=
  f.toLinearMotion.normalizedLinear z + PointQ.toComplex (f.denominator : ℝ)⁻¹ f.offset

theorem ExactIsometry.comp_normalizedApply (f g : ExactIsometry d) (hd : 0 ≤ d)
    (hf : f.denominator ≠ 0) (hg : g.denominator ≠ 0) (z : ℂ) :
    (f.comp g).normalizedApply z = f.normalizedApply (g.normalizedApply z) := by
  have hfR : (f.denominator : ℝ) ≠ 0 := by exact_mod_cast hf
  have hgR : (g.denominator : ℝ) ≠ 0 := by exact_mod_cast hg
  have ha (x y : QuadraticInt d) : (x + y).toReal = x.toReal + y.toReal := by
    change (QuadraticInt.add x y).toReal = _
    exact QuadraticInt.toReal_add x y
  have hm (x y : QuadraticInt d) : (x * y).toReal = x.toReal * y.toReal := by
    change (QuadraticInt.mul x y).toReal = _
    exact QuadraticInt.toReal_mul hd x y
  have pa (x y : PointQ d) : x + y = PointQ.add x y := rfl
  apply Complex.ext <;>
    simp [ExactIsometry.normalizedApply, ExactIsometry.comp, LinearMotion.comp,
      LinearMotion.normalizedLinear, LinearMotion.linearNumerator, LinearMotion.numerator,
      PointQ.toComplex, pa, PointQ.add, PointQ.scale, ha, hm,
      QuadraticInt.toReal_scale, Int.cast_mul] <;>
    field_simp <;> ring

theorem compositionRelationCheck_sound (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (f g h : ExactIsometry d) (hd : 0 ≤ d) (hf : f.denominator ≠ 0)
    (hg : g.denominator ≠ 0) (hcheck : spec.compositionRelationCheck axes f g h = true)
    (z : ℂ) :
    f.normalizedApply (g.normalizedApply z) =
      spec.latticeTranslation (spec.compositionCell axes (f.comp g) h).1
        (spec.compositionCell axes (f.comp g) h).2 (h.normalizedApply z) := by
  simp only [compositionRelationCheck, Bool.and_eq_true, beq_iff_eq] at hcheck
  have hlinear := (f.comp g).toLinearMotion.sameMap_sound h.toLinearMotion hcheck.1
  have hden := hcheck.1
  simp only [LinearMotion.sameMap, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hden
  have hpR : ((f.comp g).denominator : ℝ) ≠ 0 := by exact_mod_cast hden.1.1.1.1.1
  have hhR : (h.denominator : ℝ) ≠ 0 := by exact_mod_cast hden.1.1.1.1.2
  have hnum := congrArg (PointQ.toComplex 1) hcheck.2
  simp only [PointQ.toComplex_add, pointToComplex_scale, one_mul] at hnum
  have hx := congrArg Complex.re hnum
  have hy := congrArg Complex.im hnum
  simp [PointQ.toComplex, Complex.real_smul, Int.cast_mul] at hx hy
  rw [← f.comp_normalizedApply g hd hf hg, ExactIsometry.normalizedApply, hlinear,
    latticeTranslation_apply, ExactIsometry.normalizedApply]
  apply Complex.ext <;>
    simp [PointQ.toComplex] <;> field_simp <;> nlinarith [hx, hy]

@[expose] def dihedralMotion (n : Nat) (motions : List (LinearMotion d))
    (g : DihedralGroup n) : LinearMotion d :=
  match g with
  | .r i => motions.getD (2 * i.val) LinearMotion.identity
  | .sr i => motions.getD (2 * ((n - i.val) % n) + 1) LinearMotion.identity

@[expose] def linearRepresentationCheck {G : Type*} [Group G] [DecidableEq G]
    (motion : G → LinearMotion d) : Prop :=
  (motion 1).sameMap LinearMotion.identity = true ∧
    (∀ g h, ((motion g).comp (motion h)).sameMap (motion (g * h)) = true) ∧
    (∀ g h, (motion g).sameMap (motion h) = decide (g = h))

abbrev dihedralRepresentationCheck (n : Nat) (motions : List (LinearMotion d)) :=
  linearRepresentationCheck (dihedralMotion n motions)

@[expose] noncomputable def linearRepresentation {G : Type*} [Group G] [DecidableEq G]
    (motion : G → LinearMotion d) (hd : 0 ≤ d) (hcheck : linearRepresentationCheck motion) :
    G →* (ℂ →ₗ[ℝ] ℂ) where
  toFun g := (motion g).normalizedLinear
  map_one' := ((motion 1).sameMap_sound _ hcheck.1).trans
    LinearMotion.identity_normalizedLinear
  map_mul' g h := by
    rw [← LinearMotion.comp_normalizedLinear _ _ hd]
    exact (((motion g).comp (motion h)).sameMap_sound _ (hcheck.2.1 g h)).symm

theorem linearRepresentation_injective {G : Type*} [Group G] [DecidableEq G]
    (motion : G → LinearMotion d)
    (hd : 0 ≤ d) (hinj : Function.Injective (QuadraticInt.toReal : QuadraticInt d → ℝ))
    (hcheck : linearRepresentationCheck motion) :
    Function.Injective (linearRepresentation motion hd hcheck) := by
  intro g h heq
  have hself g : (motion g).denominator ≠ 0 := by
    have hs := hcheck.2.2 g g
    simp only [decide_true] at hs
    simp only [LinearMotion.sameMap, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hs
    exact hs.1.1.1.1.1
  have hs := LinearMotion.sameMap_complete _ _ hinj (hself g) (hself h) heq
  rw [hcheck.2.2] at hs
  exact of_decide_eq_true hs

@[expose] def cyclicMotion (n : Nat) (motions : List (LinearMotion d))
    (g : Multiplicative (ZMod n)) : LinearMotion d :=
  motions.getD g.toAdd.val LinearMotion.identity

theorem dihedralMotion_mem (n : Nat) (motions : List (LinearMotion d))
    (hn : 0 < n) (hlen : motions.length = 2 * n) :
    ∀ g : DihedralGroup n, dihedralMotion n motions g ∈ motions := by
  let : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  intro g
  cases g with
  | r i =>
    have hi := ZMod.val_lt i
    have hk : 2 * i.val < motions.length := by omega
    rw [dihedralMotion, List.getD_eq_getElem _ _ hk]
    exact List.mem_iff_getElem.mpr ⟨_, hk, rfl⟩
  | sr i =>
    have hi := Nat.mod_lt (n - i.val) hn
    have hk : 2 * ((n - i.val) % n) + 1 < motions.length := by omega
    rw [dihedralMotion, List.getD_eq_getElem _ _ hk]
    exact List.mem_iff_getElem.mpr ⟨_, hk, rfl⟩

theorem cyclicMotion_mem (n : Nat) (motions : List (LinearMotion d))
    (hn : 0 < n) (hlen : motions.length = n) :
    ∀ g : Multiplicative (ZMod n), cyclicMotion n motions g ∈ motions := by
  let : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  intro g
  have hk : g.toAdd.val < motions.length := by rw [hlen]; exact ZMod.val_lt _
  rw [cyclicMotion, List.getD_eq_getElem _ _ hk]
  exact List.mem_iff_getElem.mpr ⟨_, hk, rfl⟩

def HasPointGroupAction (spec : PeriodicSpec d) (G : Type*) [Group G] : Prop :=
  ∃ ρ : G →* (ℂ →ₗ[ℝ] ℂ), Function.Injective ρ ∧
    ∀ g, ∃ h : ℂ ≃ᵃⁱ[ℝ] ℂ, spec.IsTilingSymmetry h ∧
      h.linearIsometryEquiv.toLinearMap = ρ g

theorem certifiedPointGroupAction {G : Type*} [Group G] [DecidableEq G]
    (spec : PeriodicSpec d) (hd : 0 ≤ d)
    (hinj : Function.Injective (QuadraticInt.toReal : QuadraticInt d → ℝ))
    (axes : CoordinateAxes) (certificates : List (MotionCertificate d))
    (motion : G → LinearMotion d)
    (hcert : certificates.all (spec.motionCertificateCheck axes) = true)
    (hcheck : linearRepresentationCheck motion)
    (hmem : ∀ g, motion g ∈ certificates.map (·.motion.toLinearMotion)) :
    spec.HasPointGroupAction G := by
  refine ⟨linearRepresentation motion hd hcheck,
    linearRepresentation_injective motion hd hinj hcheck, ?_⟩
  intro g
  obtain ⟨certificate, hc, hm⟩ := List.mem_map.mp (hmem g)
  have hchecked : spec.motionCertificateCheck axes certificate = true := by
    simp only [List.all_eq_true] at hcert
    exact hcert certificate hc
  let symmetry : SpecSymmetry spec := ⟨axes, certificate, hchecked⟩
  refine ⟨symmetry.toIsometry hd, symmetry.isTilingSymmetry hd, ?_⟩
  rw [symmetry.toIsometry_linear]
  change certificate.motion.toLinearMotion.normalizedLinear = (motion g).normalizedLinear
  rw [hm]

def CertifiedAffineRelations (spec : PeriodicSpec d) (hd : 0 ≤ d)
    (certificates : List (MotionCertificate d)) : Prop :=
  ∀ f g : SpecSymmetry spec, f.certificate ∈ certificates → g.certificate ∈ certificates →
    ∃ h : SpecSymmetry spec, ∃ i j : Int, h.certificate ∈ certificates ∧
      ∀ z, f.toIsometry hd (g.toIsometry hd z) =
        spec.latticeTranslation i j (h.toIsometry hd z)

theorem compositionRelationsCheck_sound (spec : PeriodicSpec d) (hd : 0 ≤ d)
    (axes : CoordinateAxes) (certificates : List (MotionCertificate d))
    (hcert : certificates.all (spec.motionCertificateCheck axes) = true)
    (hrelations : spec.compositionRelationsCheck axes certificates = true) :
    CertifiedAffineRelations spec hd certificates := by
  simp only [compositionRelationsCheck, List.all_eq_true, List.any_eq_true] at hrelations
  simp only [List.all_eq_true] at hcert
  intro f g hf hg
  obtain ⟨certificate, hc, hcheck⟩ := hrelations f.certificate hf g.certificate hg
  let h : SpecSymmetry spec := ⟨axes, certificate, hcert certificate hc⟩
  let ij := spec.compositionCell axes (f.certificate.motion.comp g.certificate.motion)
    certificate.motion
  have hn (s : SpecSymmetry spec) : s.certificate.motion.denominator ≠ 0 := by
    have hs := s.orthogonalCheck
    simp only [LinearMotion.orthogonalCheck, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hs
    exact hs.1.1.1
  have happly (s : SpecSymmetry spec) (z : ℂ) :
      s.toIsometry hd z = s.certificate.motion.normalizedApply z := by
    change s.certificate.motion.toAffineIsometry hd s.orthogonalCheck z = _
    rw [ExactIsometry.toAffineIsometry_apply, ExactIsometry.normalizedApply]
    exact add_comm _ _
  refine ⟨h, ij.1, ij.2, hc, ?_⟩
  intro z
  rw [happly, happly, happly]
  exact compositionRelationCheck_sound spec axes _ _ _ hd (hn f) (hn g) hcheck z

end Tessella.Exact.PeriodicSpec

namespace Tessella.Exact

open PeriodicSpec

set_option maxRecDepth 4000

theorem square_dihedral_representation_check :
    dihedralRepresentationCheck 4 (squareSymmetries.map (·.motion.toLinearMotion)) := by
  unfold dihedralRepresentationCheck linearRepresentationCheck
  decide

theorem truncatedSquare_dihedral_representation_check :
    dihedralRepresentationCheck 4 (truncatedSquareSymmetries.map (·.motion.toLinearMotion)) := by
  unfold dihedralRepresentationCheck linearRepresentationCheck
  decide

theorem triangular_dihedral_representation_check :
    dihedralRepresentationCheck 6 (triangularSymmetries.map (·.motion.toLinearMotion)) := by
  unfold dihedralRepresentationCheck linearRepresentationCheck
  decide

theorem hexagonal_dihedral_representation_check :
    dihedralRepresentationCheck 6 (hexagonalSymmetries.map (·.motion.toLinearMotion)) := by
  unfold dihedralRepresentationCheck linearRepresentationCheck
  decide

theorem trihexagonal_dihedral_representation_check :
    dihedralRepresentationCheck 6 (trihexagonalSymmetries.map (·.motion.toLinearMotion)) := by
  unfold dihedralRepresentationCheck linearRepresentationCheck
  decide

theorem elongatedTriangular_dihedral_representation_check :
    dihedralRepresentationCheck 2 (elongatedTriangularSymmetries.map (·.motion.toLinearMotion)) := by
  unfold dihedralRepresentationCheck linearRepresentationCheck
  decide

theorem truncatedHexagonal_dihedral_representation_check :
    dihedralRepresentationCheck 6 (truncatedHexagonalSymmetries.map (·.motion.toLinearMotion)) := by
  unfold dihedralRepresentationCheck linearRepresentationCheck
  decide

theorem snubSquare_dihedral_representation_check :
    dihedralRepresentationCheck 4 (snubSquareSymmetries.map (·.motion.toLinearMotion)) := by
  unfold dihedralRepresentationCheck linearRepresentationCheck
  decide

theorem rhombitrihexagonal_dihedral_representation_check :
    dihedralRepresentationCheck 6 (rhombitrihexagonalSymmetries.map (·.motion.toLinearMotion)) := by
  unfold dihedralRepresentationCheck linearRepresentationCheck
  decide

theorem truncatedTrihexagonal_dihedral_representation_check :
    dihedralRepresentationCheck 6 (truncatedTrihexagonalSymmetries.map (·.motion.toLinearMotion)) := by
  unfold dihedralRepresentationCheck linearRepresentationCheck
  decide

theorem snubHexagonal_cyclic_representation_check :
    linearRepresentationCheck
      (cyclicMotion 6 (snubHexagonalSymmetries.map (·.motion.toLinearMotion))) := by
  unfold linearRepresentationCheck
  decide

theorem square_point_group_action : squareSpec.HasPointGroupAction (DihedralGroup 4) :=
  certifiedPointGroupAction squareSpec (by decide) QuadraticInt.toReal_injective_two
    (0, 2) squareSymmetries _ square_symmetry_certificates
    square_dihedral_representation_check (dihedralMotion_mem _ _ (by decide) (by decide))

theorem truncatedSquare_point_group_action :
    truncatedSquareSpec.HasPointGroupAction (DihedralGroup 4) :=
  certifiedPointGroupAction truncatedSquareSpec (by decide) QuadraticInt.toReal_injective_two
    (0, 2) truncatedSquareSymmetries _ truncatedSquare_symmetry_certificates
    truncatedSquare_dihedral_representation_check (dihedralMotion_mem _ _ (by decide) (by decide))

theorem triangular_point_group_action : triangularSpec.HasPointGroupAction (DihedralGroup 6) :=
  certifiedPointGroupAction triangularSpec (by decide) QuadraticInt.toReal_injective_three
    (0, 3) triangularSymmetries _ triangular_symmetry_certificates
    triangular_dihedral_representation_check (dihedralMotion_mem _ _ (by decide) (by decide))

theorem hexagonal_point_group_action : hexagonalSpec.HasPointGroupAction (DihedralGroup 6) :=
  certifiedPointGroupAction hexagonalSpec (by decide) QuadraticInt.toReal_injective_three
    (0, 3) hexagonalSymmetries _ hexagonal_symmetry_certificates
    hexagonal_dihedral_representation_check (dihedralMotion_mem _ _ (by decide) (by decide))

theorem trihexagonal_point_group_action : trihexagonalSpec.HasPointGroupAction (DihedralGroup 6) :=
  certifiedPointGroupAction trihexagonalSpec (by decide) QuadraticInt.toReal_injective_three
    (0, 3) trihexagonalSymmetries _ trihexagonal_symmetry_certificates
    trihexagonal_dihedral_representation_check (dihedralMotion_mem _ _ (by decide) (by decide))

theorem elongatedTriangular_point_group_action :
    elongatedTriangularSpec.HasPointGroupAction (DihedralGroup 2) :=
  certifiedPointGroupAction elongatedTriangularSpec (by decide) QuadraticInt.toReal_injective_three
    (0, 2) elongatedTriangularSymmetries _ elongatedTriangular_symmetry_certificates
    elongatedTriangular_dihedral_representation_check (dihedralMotion_mem _ _ (by decide) (by decide))

theorem truncatedHexagonal_point_group_action :
    truncatedHexagonalSpec.HasPointGroupAction (DihedralGroup 6) :=
  certifiedPointGroupAction truncatedHexagonalSpec (by decide) QuadraticInt.toReal_injective_three
    (0, 2) truncatedHexagonalSymmetries _ truncatedHexagonal_symmetry_certificates
    truncatedHexagonal_dihedral_representation_check (dihedralMotion_mem _ _ (by decide) (by decide))

theorem snubSquare_point_group_action : snubSquareSpec.HasPointGroupAction (DihedralGroup 4) :=
  certifiedPointGroupAction snubSquareSpec (by decide) QuadraticInt.toReal_injective_three
    (0, 2) snubSquareSymmetries _ snubSquare_symmetry_certificates
    snubSquare_dihedral_representation_check (dihedralMotion_mem _ _ (by decide) (by decide))

theorem snubHexagonal_point_group_action :
    snubHexagonalSpec.HasPointGroupAction (Multiplicative (ZMod 6)) :=
  certifiedPointGroupAction snubHexagonalSpec (by decide) QuadraticInt.toReal_injective_three
    (0, 3) snubHexagonalSymmetries _ snubHexagonal_symmetry_certificates
    snubHexagonal_cyclic_representation_check (cyclicMotion_mem _ _ (by decide) (by decide))

theorem rhombitrihexagonal_point_group_action :
    rhombitrihexagonalSpec.HasPointGroupAction (DihedralGroup 6) :=
  certifiedPointGroupAction rhombitrihexagonalSpec (by decide) QuadraticInt.toReal_injective_three
    (0, 2) rhombitrihexagonalSymmetries _ rhombitrihexagonal_symmetry_certificates
    rhombitrihexagonal_dihedral_representation_check (dihedralMotion_mem _ _ (by decide) (by decide))

theorem truncatedTrihexagonal_point_group_action :
    truncatedTrihexagonalSpec.HasPointGroupAction (DihedralGroup 6) :=
  certifiedPointGroupAction truncatedTrihexagonalSpec (by decide) QuadraticInt.toReal_injective_three
    (0, 3) truncatedTrihexagonalSymmetries _ truncatedTrihexagonal_symmetry_certificates
    truncatedTrihexagonal_dihedral_representation_check (dihedralMotion_mem _ _ (by decide) (by decide))

theorem square_affine_composition_relations :
    CertifiedAffineRelations squareSpec (by decide) squareSymmetries :=
  compositionRelationsCheck_sound _ _ (0, 2) _ square_symmetry_certificates
    square_composition_relations_check

theorem truncatedSquare_affine_composition_relations :
    CertifiedAffineRelations truncatedSquareSpec (by decide) truncatedSquareSymmetries :=
  compositionRelationsCheck_sound _ _ (0, 2) _ truncatedSquare_symmetry_certificates
    truncatedSquare_composition_relations_check

theorem triangular_affine_composition_relations :
    CertifiedAffineRelations triangularSpec (by decide) triangularSymmetries :=
  compositionRelationsCheck_sound _ _ (0, 3) _ triangular_symmetry_certificates
    triangular_composition_relations_check

theorem hexagonal_affine_composition_relations :
    CertifiedAffineRelations hexagonalSpec (by decide) hexagonalSymmetries :=
  compositionRelationsCheck_sound _ _ (0, 3) _ hexagonal_symmetry_certificates
    hexagonal_composition_relations_check

theorem trihexagonal_affine_composition_relations :
    CertifiedAffineRelations trihexagonalSpec (by decide) trihexagonalSymmetries :=
  compositionRelationsCheck_sound _ _ (0, 3) _ trihexagonal_symmetry_certificates
    trihexagonal_composition_relations_check

theorem elongatedTriangular_affine_composition_relations :
    CertifiedAffineRelations elongatedTriangularSpec (by decide) elongatedTriangularSymmetries :=
  compositionRelationsCheck_sound _ _ (0, 2) _ elongatedTriangular_symmetry_certificates
    elongatedTriangular_composition_relations_check

theorem truncatedHexagonal_affine_composition_relations :
    CertifiedAffineRelations truncatedHexagonalSpec (by decide) truncatedHexagonalSymmetries :=
  compositionRelationsCheck_sound _ _ (0, 2) _ truncatedHexagonal_symmetry_certificates
    truncatedHexagonal_composition_relations_check

theorem snubSquare_affine_composition_relations :
    CertifiedAffineRelations snubSquareSpec (by decide) snubSquareSymmetries :=
  compositionRelationsCheck_sound _ _ (0, 2) _ snubSquare_symmetry_certificates
    snubSquare_composition_relations_check

theorem snubHexagonal_affine_composition_relations :
    CertifiedAffineRelations snubHexagonalSpec (by decide) snubHexagonalSymmetries :=
  compositionRelationsCheck_sound _ _ (0, 3) _ snubHexagonal_symmetry_certificates
    snubHexagonal_composition_relations_check

theorem rhombitrihexagonal_affine_composition_relations :
    CertifiedAffineRelations rhombitrihexagonalSpec (by decide) rhombitrihexagonalSymmetries :=
  compositionRelationsCheck_sound _ _ (0, 2) _ rhombitrihexagonal_symmetry_certificates
    rhombitrihexagonal_composition_relations_check

theorem truncatedTrihexagonal_affine_composition_relations :
    CertifiedAffineRelations truncatedTrihexagonalSpec (by decide) truncatedTrihexagonalSymmetries :=
  compositionRelationsCheck_sound _ _ (0, 3) _ truncatedTrihexagonal_symmetry_certificates
    truncatedTrihexagonal_composition_relations_check

@[expose] noncomputable def snubSquareGlide : ℂ ≃ᵃⁱ[ℝ] ℂ :=
  (⟨(0, 2), snubSquareSymmetries[1]'(by decide), by decide⟩ :
    SpecSymmetry snubSquareSpec).toIsometry (by decide)

theorem snubSquareGlide_isTilingSymmetry : snubSquareSpec.IsTilingSymmetry snubSquareGlide :=
  SpecSymmetry.isTilingSymmetry _ _

private theorem snubSquareGlide_apply (z : ℂ) :
    snubSquareGlide z =
      ⟨(z.re + Real.sqrt 3 * z.im) / 2 + 2,
        (Real.sqrt 3 * z.re - z.im) / 2 + 2⟩ := by
  unfold snubSquareGlide SpecSymmetry.toIsometry
  rw [ExactIsometry.toAffineIsometry_apply]
  apply Complex.ext <;>
    norm_num [snubSquareSymmetries, LinearMotion.normalizedLinear,
      LinearMotion.linearNumerator, PointQ.toComplex, QuadraticInt.toReal] <;> ring

theorem snubSquareGlide_squared (z : ℂ) :
    snubSquareGlide (snubSquareGlide z) = snubSquareSpec.latticeTranslation 1 1 z := by
  have hs : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [snubSquareGlide_apply, snubSquareGlide_apply, latticeTranslation_apply,
    cellOffset_toComplex]
  apply Complex.ext <;>
    norm_num [snubSquareSpec, q3, p3, PointQ.toComplex, QuadraticInt.toReal] <;>
    ring_nf <;> norm_num [hs] <;> ring

theorem snubSquareGlide_no_fixed_point (z : ℂ) : snubSquareGlide z ≠ z := by
  intro hz
  have htwice := (congrArg snubSquareGlide hz).trans hz
  rw [snubSquareGlide_squared, latticeTranslation_apply, cellOffset_toComplex] at htwice
  have hre := congrArg Complex.re htwice
  norm_num [snubSquareSpec, q3, p3, PointQ.toComplex, QuadraticInt.toReal] at hre
  nlinarith [Real.sqrt_nonneg (3 : ℝ)]

theorem elongatedTriangular_centered_rectangular_basis :
    elongatedTriangularSpec.latticeV.scale 2 =
      elongatedTriangularSpec.latticeU + p3 0 0 4 2 := by
  have pa {d : Int} (x y : PointQ d) : x + y = PointQ.add x y := rfl
  have qa {d : Int} (x y : QuadraticInt d) : x + y = QuadraticInt.add x y := rfl
  norm_num [elongatedTriangularSpec, q3, p3, pa, qa, PointQ.add, PointQ.scale,
    QuadraticInt.scale, QuadraticInt.add]

end Tessella.Exact
