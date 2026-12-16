module

public import Tessella.Proofs.Core.Algebra.Zeta10
public import Tessella.Exact.Tilings.Penrose.P2
public import Tessella.Proofs.Tilings.Penrose.ExactBridge.P2Bridge
public import Tessella.Proofs.Tilings.Penrose.Substitution.WheelEdges

/-!
# Exact P2 correspondence

This module proves that the executable `Tessella.Exact.P2` generator maps to
the Complex P2 model through the single {lit}`Zeta10 →+* ℂ` ring homomorphism.
-/

@[expose] public section

namespace Tessella.Proofs.ExactP2

open Tessella.Exact
open Tessella.Proofs.P2

/-- Interpret an exact half in the ideal Complex P2 model. -/
noncomputable def toHalf (half : Tessella.Exact.P2.ExactHalf) : Tessella.Proofs.P2.Triangle :=
  half.map Zeta10.toComplexHom

theorem toHalf_injective : Function.Injective toHalf := by
  intro left right h
  cases left
  cases right
  simp only [toHalf, Tessella.Exact.P2.Half.map, Tessella.Exact.P2.Half.mk.injEq] at h
  rcases h with ⟨rfl, ha, hb, hc⟩
  have ha' := Zeta10.toComplexHom_injective ha
  have hb' := Zeta10.toComplexHom_injective hb
  have hc' := Zeta10.toComplexHom_injective hc
  simp [ha', hb', hc']

theorem exact_sameSeam_to_legacy
    (exactLeft exactRight : Tessella.Exact.P2.ExactHalf)
    (legacyLeft legacyRight : Tessella.Proofs.Triangle)
    (hleft : toHalf exactLeft = ofTriangle legacyLeft)
    (hright : toHalf exactRight = ofTriangle legacyRight)
    (hs : Tessella.Exact.P2.sameSeam exactLeft exactRight = true) :
    Tessella.Proofs.SameSeamSegment legacyLeft legacyRight := by
  simp only [Tessella.Exact.P2.sameSeam, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hs
  have hbl := congrArg Tessella.Exact.P2.Half.b hleft
  have hcl := congrArg Tessella.Exact.P2.Half.c hleft
  have hbr := congrArg Tessella.Exact.P2.Half.b hright
  have hcr := congrArg Tessella.Exact.P2.Half.c hright
  rcases hs with ⟨_, hdirect | hreverse⟩
  · rcases hdirect with ⟨hb, hc⟩
    rw [Tessella.Proofs.SameSeamSegment]
    apply Or.inl
    refine ⟨ofPoint_injective ?_, ofPoint_injective ?_⟩
    · simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle] using
        hbl.symm.trans ((congrArg Zeta10.toComplexHom hb).trans hbr)
    · simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle] using
        hcl.symm.trans ((congrArg Zeta10.toComplexHom hc).trans hcr)
  · rcases hreverse with ⟨hb, hc⟩
    rw [Tessella.Proofs.SameSeamSegment]
    apply Or.inr
    refine ⟨ofPoint_injective ?_, ofPoint_injective ?_⟩
    · simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle] using
        hbl.symm.trans ((congrArg Zeta10.toComplexHom hb).trans hcr)
    · simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle] using
        hcl.symm.trans ((congrArg Zeta10.toComplexHom hc).trans hbr)

theorem legacy_sameSeam_to_exact
    (exactLeft exactRight : Tessella.Exact.P2.ExactHalf)
    (legacyLeft legacyRight : Tessella.Proofs.Triangle)
    (hleft : toHalf exactLeft = ofTriangle legacyLeft)
    (hright : toHalf exactRight = ofTriangle legacyRight)
    (hkind : legacyLeft.kind = legacyRight.kind)
    (hs : Tessella.Proofs.SameSeamSegment legacyLeft legacyRight) :
    Tessella.Exact.P2.sameSeam exactLeft exactRight = true := by
  have hbl := congrArg Tessella.Exact.P2.Half.b hleft
  have hcl := congrArg Tessella.Exact.P2.Half.c hleft
  have hbr := congrArg Tessella.Exact.P2.Half.b hright
  have hcr := congrArg Tessella.Exact.P2.Half.c hright
  have hkind' := congrArg Tessella.Exact.P2.Half.kind hleft
  have hkind'' := congrArg Tessella.Exact.P2.Half.kind hright
  simp only [Tessella.Exact.P2.sameSeam, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · have hkL : exactLeft.kind = Tessella.Exact.P2.Kind.ofBool legacyLeft.kind := by
      simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle] using hkind'
    have hkR : exactRight.kind = Tessella.Exact.P2.Kind.ofBool legacyRight.kind := by
      simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle] using hkind''
    rw [hkL, hkR, hkind]
  rw [Tessella.Proofs.SameSeamSegment] at hs
  rcases hs with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · left
    constructor
    · exact Zeta10.toComplexHom_injective
        (by simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle] using
          hbl.trans ((congrArg ofPoint hb).trans hbr.symm))
    · exact Zeta10.toComplexHom_injective
        (by simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle] using
          hcl.trans ((congrArg ofPoint hc).trans hcr.symm))
  · right
    constructor
    · exact Zeta10.toComplexHom_injective
        (by simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle] using
          hbl.trans ((congrArg ofPoint hb).trans hcr.symm))
    · exact Zeta10.toComplexHom_injective
        (by simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle] using
          hcl.trans ((congrArg ofPoint hc).trans hbr.symm))

/-- The exact split parameter is the inverse golden ratio. -/
theorem toComplex_inverseGoldenRatio :
    Zeta10.toComplexHom Tessella.Exact.P2.inverseGoldenRatio =
      (Real.goldenRatio⁻¹ : ℂ) := by
  rw [Tessella.Exact.P2.inverseGoldenRatio]
  rw [map_sub, map_add]
  have hpow : Zeta10.toComplexHom (Zeta10.pow Zeta10.zeta 9) = ζ ^ 9 :=
    by
      have h := Zeta10.toComplexHom_pow Zeta10.zeta 9
      rw [Zeta10.toComplexHom_zeta] at h
      exact h
  rw [hpow, Zeta10.toComplexHom_zeta, Zeta10.toComplexHom_one]
  have hzinv : ζ ^ 9 = ζ⁻¹ := by
    calc
      ζ ^ 9 = ζ ^ 9 * 1 := by ring
      _ = ζ ^ 9 * (ζ * ζ⁻¹) := by rw [mul_inv_cancel₀
          (zeta_isPrimitiveRoot.ne_zero (by norm_num))]
      _ = ζ ^ 10 * ζ⁻¹ := by ring
      _ = ζ⁻¹ := by rw [zeta_wheel_closes]; ring
  rw [hzinv, zeta_plus_inv]
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 :=
    Real.goldenRatio_sq
  have hreal : Real.goldenRatio - 1 = Real.goldenRatio⁻¹ := by
    rw [inv_eq_one_div]
    apply (eq_div_iff hφ).2
    nlinarith [hsq]
  exact_mod_cast hreal

/-- Exact interpolation maps through the ring homomorphism. -/
theorem toComplex_lineMap (a b : Zeta10) :
    Zeta10.toComplexHom (Tessella.Exact.P2.lineMap a b) =
      Tessella.Proofs.P2.lineMap (Zeta10.toComplexHom a) (Zeta10.toComplexHom b)
        Real.goldenRatio⁻¹ := by
  have hlinear : Tessella.Exact.P2.lineMap a b =
      Zeta10.add a (Zeta10.mul Tessella.Exact.P2.inverseGoldenRatio
        (Zeta10.sub b a)) := by
    cases a
    cases b
    rw [Tessella.Exact.P2.inverseGoldenRatio_coeffs]
    apply Zeta10.ext <;> simp [Tessella.Exact.P2.lineMap,
      Zeta10.mul, Zeta10.sub, Zeta10.add]
    all_goals ring
  rw [hlinear]
  change Zeta10.toComplex (Zeta10.add a
      (Zeta10.mul Tessella.Exact.P2.inverseGoldenRatio (Zeta10.sub b a))) = _
  rw [Zeta10.toComplex_add, Zeta10.toComplex_mul, Zeta10.toComplex_sub]
  have ht : Zeta10.toComplex Tessella.Exact.P2.inverseGoldenRatio =
      (Real.goldenRatio⁻¹ : ℂ) := by
    simpa [Zeta10.toComplexHom] using toComplex_inverseGoldenRatio
  rw [ht]
  simp [Tessella.Proofs.P2.lineMap, Tessella.Proofs.lineMap, Zeta10.toComplexHom]
  ring

/-- One exact P2 substitution step is exactly the Complex branch. -/
theorem children_correspond (half : Tessella.Exact.P2.ExactHalf) :
    (Tessella.Exact.P2.children half).map toHalf =
      Tessella.Proofs.P2.children (toHalf half) Real.goldenRatio⁻¹ :=
  Tessella.Exact.P2.Half.children_map Zeta10.toComplexHom Tessella.Exact.P2.lineMap
    (fun a b => Tessella.Proofs.P2.lineMap a b Real.goldenRatio⁻¹) toComplex_lineMap half

/-- {lit}`ℤ[ζ₁₀]` wheel axes are powers of the Complex root. -/
theorem wheel_axis_eq (radius : Int) (i : Nat) :
    (radius : ℂ) * ζ ^ (2 * i) = ray (radius : ℝ) (2 * Real.pi * (i : ℝ) / 5) := by
  have hu : unit (2 * Real.pi * (i : ℝ) / 5) = ζ ^ (2 * i) := by
    rw [show 2 * Real.pi * (i : ℝ) / 5 =
      ((2 * i : ℕ) : ℝ) * (Real.pi / 5) by push_cast; ring,
      unit_nat_mul, unit_pi_div_five]
  simp [ray, hu]

theorem wheel_axis (radius : Int) (i : Nat) :
    Zeta10.toComplexHom
      (Zeta10.scale (Zeta10.pow Zeta10.zeta (2 * i)) radius) =
        ray (radius : ℝ) (2 * Real.pi * (i : ℝ) / 5) := by
  simp [wheel_axis_eq]

/-- One exact wheel seed agrees with the Complex wheel seed. -/
theorem wheelHalf_correspond (radius : Int) (i : Fin 5) (positive : Bool) :
    toHalf (Tessella.Exact.P2.wheelHalf radius i positive) =
      wheelTriangle (radius : ℝ) 0 i positive := by
  have hzeta : ζ ^ 9 = ζ⁻¹ := by
    calc
      ζ ^ 9 = ζ ^ 9 * 1 := by ring
      _ = ζ ^ 9 * (ζ * ζ⁻¹) := by rw [mul_inv_cancel₀
          (zeta_isPrimitiveRoot.ne_zero (by norm_num))]
      _ = ζ ^ 10 * ζ⁻¹ := by ring
      _ = ζ⁻¹ := by rw [zeta_wheel_closes]; ring
  cases positive <;>
    simp [Tessella.Exact.P2.wheelHalf, toHalf, Tessella.Exact.P2.Half.map,
      wheelTriangle, wheel_axis_eq, hzeta]

/-- Natural-indexed wrapper for the concrete executable wheel. -/
theorem wheelHalf_correspond_nat (radius : Int) (i : Nat) (hi : i < 5)
    (positive : Bool) :
    toHalf (Tessella.Exact.P2.wheelHalf radius i positive) =
      wheelTriangle (radius : ℝ) 0 ⟨i, hi⟩ positive :=
  wheelHalf_correspond radius ⟨i, hi⟩ positive

/-- The ideal Complex counterpart of the executable five-axis seed list. -/
noncomputable def modelWheel (radius : ℝ) : List P2.Triangle :=
  [wheelTriangle radius 0 ⟨0, by norm_num⟩ false,
    wheelTriangle radius 0 ⟨0, by norm_num⟩ true,
    wheelTriangle radius 0 ⟨1, by norm_num⟩ false,
    wheelTriangle radius 0 ⟨1, by norm_num⟩ true,
    wheelTriangle radius 0 ⟨2, by norm_num⟩ false,
    wheelTriangle radius 0 ⟨2, by norm_num⟩ true,
    wheelTriangle radius 0 ⟨3, by norm_num⟩ false,
    wheelTriangle radius 0 ⟨3, by norm_num⟩ true,
    wheelTriangle radius 0 ⟨4, by norm_num⟩ false,
    wheelTriangle radius 0 ⟨4, by norm_num⟩ true]

/-- The exact P2 seed list maps to the Complex wheel. -/
theorem initialWheel_correspond (radius : Int) :
    (Tessella.Exact.P2.initialWheel radius).map toHalf =
      modelWheel (radius : ℝ) := by
  simp only [Tessella.Exact.P2.initialWheel, modelWheel, List.map_cons, List.map_nil]
  rw [wheelHalf_correspond_nat radius 0 (by norm_num) false,
    wheelHalf_correspond_nat radius 0 (by norm_num) true,
    wheelHalf_correspond_nat radius 1 (by norm_num) false,
    wheelHalf_correspond_nat radius 1 (by norm_num) true,
    wheelHalf_correspond_nat radius 2 (by norm_num) false,
    wheelHalf_correspond_nat radius 2 (by norm_num) true,
    wheelHalf_correspond_nat radius 3 (by norm_num) false,
    wheelHalf_correspond_nat radius 3 (by norm_num) true,
    wheelHalf_correspond_nat radius 4 (by norm_num) false,
    wheelHalf_correspond_nat radius 4 (by norm_num) true]

/-- One executable subdivision level maps to one Complex subdivision level. -/
theorem subdivide_correspond (halves : List Tessella.Exact.P2.ExactHalf) :
    (Tessella.Exact.P2.subdivide halves).map toHalf =
      (halves.map toHalf).flatMap (fun tri =>
        Tessella.Proofs.P2.children tri Real.goldenRatio⁻¹) := by
  simp [Tessella.Exact.P2.subdivide, List.map_flatMap, List.flatMap_map, children_correspond]

/-- Recursive ideal subdivision used by the correspondence statement. -/
noncomputable def modelHalves (radius : ℝ) : Nat → List P2.Triangle
  | 0 => modelWheel radius
  | n + 1 => (modelHalves radius n).flatMap
      (fun tri => Tessella.Proofs.P2.children tri Real.goldenRatio⁻¹)

noncomputable def legacyWheel (radius : ℝ) : List Tessella.Proofs.Triangle :=
  [Tessella.Proofs.p2WheelTriangle radius 0 0 false,
    Tessella.Proofs.p2WheelTriangle radius 0 0 true,
    Tessella.Proofs.p2WheelTriangle radius 0 1 false,
    Tessella.Proofs.p2WheelTriangle radius 0 1 true,
    Tessella.Proofs.p2WheelTriangle radius 0 2 false,
    Tessella.Proofs.p2WheelTriangle radius 0 2 true,
    Tessella.Proofs.p2WheelTriangle radius 0 3 false,
    Tessella.Proofs.p2WheelTriangle radius 0 3 true,
    Tessella.Proofs.p2WheelTriangle radius 0 4 false,
    Tessella.Proofs.p2WheelTriangle radius 0 4 true]

theorem modelWheel_eq_legacy (radius : ℝ) :
    modelWheel radius = (legacyWheel radius).map ofTriangle := by
  simp [modelWheel, legacyWheel, ← Tessella.Proofs.P2.ofTriangle_p2Wheel]

noncomputable def legacyHalves (radius : ℝ) : Nat → List Tessella.Proofs.Triangle
  | 0 => legacyWheel radius
  | n + 1 => (legacyHalves radius n).flatMap
      (fun tri => Tessella.Proofs.p2Children tri Real.goldenRatio⁻¹)

theorem modelHalves_eq_legacy (radius : ℝ) (depth : Nat) :
    modelHalves radius depth =
      (legacyHalves radius depth).map ofTriangle := by
  induction depth with
  | zero => exact modelWheel_eq_legacy radius
  | succ depth ih =>
      rw [modelHalves, legacyHalves, ih, List.map_flatMap]
      simp [List.flatMap_map, Tessella.Proofs.P2.ofTriangle_children]

theorem legacyWheel_eq_wheelRoots (radius : ℝ) :
    legacyWheel radius =
      Tessella.Proofs.p2WheelRoots radius 0 := by
    unfold legacyWheel Tessella.Proofs.p2WheelRoots
      Tessella.Proofs.p2WheelIndices
    have hrange : List.range 5 = [0, 1, 2, 3, 4] := by decide
    rw [hrange]
    rfl

theorem legacyHalves_eq_triangleLevels (radius : ℝ) (depth : Nat) :
    legacyHalves radius depth =
      Tessella.Proofs.triangleLevels
        (fun tri => Tessella.Proofs.p2Children tri Real.goldenRatio⁻¹)
        (Tessella.Proofs.p2WheelRoots radius 0) depth := by
  induction depth with
  | zero => exact legacyWheel_eq_wheelRoots radius
  | succ depth ih =>
      rw [legacyHalves, ih, Tessella.Proofs.triangleLevels]

theorem inverseGoldenRatio_eq_real :
    Tessella.Proofs.inverseGoldenRatio = Real.goldenRatio⁻¹ := by
  have hgold : Tessella.Proofs.goldenRatio = Real.goldenRatio := by
    have ht := Tessella.Proofs.golden_ratio_properties.1
    have htsq := Tessella.Proofs.golden_ratio_properties.2.2.1
    have hrsq := Real.goldenRatio_sq
    have hrpos := Real.goldenRatio_pos
    have hprod :
        (Tessella.Proofs.goldenRatio - Real.goldenRatio) *
          (Tessella.Proofs.goldenRatio + Real.goldenRatio - 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hprod with h | h <;> linarith
  simp [Tessella.Proofs.inverseGoldenRatio, one_div, hgold]

theorem legacyHalves_eq_wheel_levels (radius : ℝ) (depth : Nat) :
    legacyHalves radius depth =
      Tessella.Proofs.triangleLevels
        (fun tri => Tessella.Proofs.p2Children tri
          Tessella.Proofs.inverseGoldenRatio)
        (Tessella.Proofs.p2WheelRoots radius 0) depth := by
  rw [legacyHalves_eq_triangleLevels, inverseGoldenRatio_eq_real]

/-- Every finite exact executable half agrees through the ring homomorphism
    with the recursive Complex P2 model. -/
theorem generateHalves_correspond (radius : Int) (depth : Nat) :
    (Tessella.Exact.P2.generateHalves radius depth).map toHalf =
      modelHalves (radius : ℝ) depth := by
  induction depth with
  | zero =>
      simpa [Tessella.Exact.P2.generateHalves, Tessella.Exact.P2.Half.iterateSubdivide,
        modelHalves] using initialWheel_correspond radius
  | succ depth ih =>
      change (Tessella.Exact.P2.subdivide (Tessella.Exact.P2.generateHalves radius depth)).map toHalf =
        (modelHalves (radius : ℝ) depth).flatMap
          (fun tri => Tessella.Proofs.P2.children tri Real.goldenRatio⁻¹)
      rw [subdivide_correspond, ih]

/-- The exact executable wheel is mapped to the legacy model whose finite-patch
    theorems are already established. -/
theorem generateHalves_corresponds_legacy (radius : Int) (depth : Nat) :
    (Tessella.Exact.P2.generateHalves radius depth).map toHalf =
      (legacyHalves (radius : ℝ) depth).map ofTriangle := by
  rw [generateHalves_correspond, modelHalves_eq_legacy]

theorem generateHalves_length_eq_legacy (radius : Int) (depth : Nat) :
    (Tessella.Exact.P2.generateHalves radius depth).length =
      (legacyHalves (radius : ℝ) depth).length := by
  have h := congrArg List.length (generateHalves_corresponds_legacy radius depth)
  simpa using h

theorem generateHalves_at_corresponds_legacy
    (radius : Int) (depth index : Nat)
    (hindex : index < (Tessella.Exact.P2.generateHalves radius depth).length) :
    toHalf ((Tessella.Exact.P2.generateHalves radius depth).get
      ⟨index, hindex⟩) =
      ofTriangle ((legacyHalves (radius : ℝ) depth).get
        ⟨index, hindex.trans_eq
          (generateHalves_length_eq_legacy radius depth)⟩) := by
  have hcorr := generateHalves_corresponds_legacy radius depth
  have hlength := (List.ext_get_iff.mp hcorr).1
  have hmap : index < ((Tessella.Exact.P2.generateHalves radius depth).map toHalf).length := by
    simpa using hindex
  have hlegacy : index < ((legacyHalves (radius : ℝ) depth).map ofTriangle).length := by
    rw [← hlength]
    exact hmap
  have hget := (List.ext_get_iff.mp hcorr).2 index hmap hlegacy
  simpa [List.getElem_map] using hget

theorem legacyHalves_nodup (radius : ℝ) (depth : Nat)
    (hr : radius ≠ 0) : (legacyHalves radius depth).Nodup := by
  rw [legacyHalves_eq_wheel_levels]
  exact Tessella.Proofs.p2_wheel_levels_nodup radius 0 hr depth

theorem exact_sameSeam_at_to_legacy
    (radius : Int) (depth : Nat) (left right : Nat)
    (hl : left < (Tessella.Exact.P2.generateHalves radius depth).length)
    (hr : right < (Tessella.Exact.P2.generateHalves radius depth).length)
    (hs : Tessella.Exact.P2.sameSeam
      ((Tessella.Exact.P2.generateHalves radius depth).get ⟨left, hl⟩)
      ((Tessella.Exact.P2.generateHalves radius depth).get ⟨right, hr⟩) = true) :
    Tessella.Proofs.SameSeamSegment
      ((legacyHalves (radius : ℝ) depth).get
        ⟨left, hl.trans_eq (generateHalves_length_eq_legacy radius depth)⟩)
      ((legacyHalves (radius : ℝ) depth).get
        ⟨right, hr.trans_eq (generateHalves_length_eq_legacy radius depth)⟩) :=
  exact_sameSeam_to_legacy
    ((Tessella.Exact.P2.generateHalves radius depth).get ⟨left, hl⟩)
    ((Tessella.Exact.P2.generateHalves radius depth).get ⟨right, hr⟩)
    _
    _
    (generateHalves_at_corresponds_legacy radius depth left hl)
    (generateHalves_at_corresponds_legacy radius depth right hr) hs

theorem legacy_sameSeam_at_to_exact
    (radius : Int) (depth : Nat) (left right : Nat)
    (hl : left < (Tessella.Exact.P2.generateHalves radius depth).length)
    (hr : right < (Tessella.Exact.P2.generateHalves radius depth).length)
    (hkind : ((legacyHalves (radius : ℝ) depth).get
      ⟨left, hl.trans_eq (generateHalves_length_eq_legacy radius depth)⟩).kind =
      ((legacyHalves (radius : ℝ) depth).get
        ⟨right, hr.trans_eq (generateHalves_length_eq_legacy radius depth)⟩).kind)
    (hs : Tessella.Proofs.SameSeamSegment
      ((legacyHalves (radius : ℝ) depth).get
        ⟨left, hl.trans_eq (generateHalves_length_eq_legacy radius depth)⟩)
      ((legacyHalves (radius : ℝ) depth).get
        ⟨right, hr.trans_eq (generateHalves_length_eq_legacy radius depth)⟩)) :
    Tessella.Exact.P2.sameSeam
      ((Tessella.Exact.P2.generateHalves radius depth).get ⟨left, hl⟩)
      ((Tessella.Exact.P2.generateHalves radius depth).get ⟨right, hr⟩) = true :=
  legacy_sameSeam_to_exact
    ((Tessella.Exact.P2.generateHalves radius depth).get ⟨left, hl⟩)
    ((Tessella.Exact.P2.generateHalves radius depth).get ⟨right, hr⟩)
    _
    _
    (generateHalves_at_corresponds_legacy radius depth left hl)
    (generateHalves_at_corresponds_legacy radius depth right hr) hkind hs

private theorem normSq_ofPoint (p : ℂ) :
    Complex.normSq (ofPoint p) =
      Tessella.Proofs.squaredDistance p Tessella.Proofs.wheelOrigin := by
  simp [Tessella.Proofs.squaredDistance, show Tessella.Proofs.wheelOrigin = 0 from rfl]

private theorem signedArea_ofPoint (a b c : ℂ) :
    Tessella.Proofs.signedArea (ofPoint a) (ofPoint b) (ofPoint c) =
      Tessella.Proofs.triangleDeterminant a b c := by
  simp [Tessella.Proofs.signedArea, ofPoint, Tessella.Proofs.triangleDeterminant]
  ring

private theorem partnerCandidates_eq_singleton_of_unique
    (halves : List Tessella.Exact.P2.ExactHalf) (i j : Nat)
    (hj : j < halves.length) (hne : j ≠ i)
    (hsame : Tessella.Exact.P2.sameSeam halves[i]! halves[j]! = true)
    (huniq : ∀ c, c < halves.length → c ≠ i →
      Tessella.Exact.P2.sameSeam halves[i]! halves[c]! = true → c = j) :
    Tessella.Exact.P2.partnerCandidates halves i = [j] := by
  apply Tessella.Exact.P2.list_eq_singleton_of_nodup
  · simpa [Tessella.Exact.P2.partnerCandidates] using
      List.Nodup.filter _ List.nodup_range
  · simpa [Tessella.Exact.P2.partnerCandidates, hj, hne] using hsame
  · intro c hc
    simp only [Tessella.Exact.P2.partnerCandidates, List.mem_filter,
      List.mem_range, Bool.and_eq_true, bne_iff_ne] at hc
    exact huniq c hc.1 hc.2.1 hc.2.2

/-- For an unpruned exact finite-level P2 half with a seam endpoint in the
closed inner disk ({lit}`|z| ≤ 0.9 · |radius|`), the executable merger finds its
unique same-kind partner on the opposite side of the seam and emits their
merged quadrilateral. -/
theorem generateTiles_pairs_closed_disk_half
    (radius : Int) (depth index : Nat)
    (hindex : index < (Tessella.Exact.P2.generateHalves radius depth).length)
    (hr : radius ≠ 0)
    (hinside :
      Complex.normSq (Zeta10.toComplexHom
        ((Tessella.Exact.P2.generateHalves radius depth)[index]).b) ≤
        (9 / 10 * (radius : ℝ)) ^ 2 ∨
      Complex.normSq (Zeta10.toComplexHom
        ((Tessella.Exact.P2.generateHalves radius depth)[index]).c) ≤
        (9 / 10 * (radius : ℝ)) ^ 2) :
    let exact := Tessella.Exact.P2.generateHalves radius depth
    let left := exact[index]
    ∃ partnerIndex, ∃ hpartner : partnerIndex < exact.length,
      let right := exact[partnerIndex]
      partnerIndex ≠ index ∧
      right.kind = left.kind ∧
      Tessella.Proofs.signedArea
        (Zeta10.toComplexHom left.a) (Zeta10.toComplexHom left.b)
        (Zeta10.toComplexHom left.c) *
      Tessella.Proofs.signedArea
        (Zeta10.toComplexHom right.a) (Zeta10.toComplexHom left.b)
        (Zeta10.toComplexHom left.c) < 0 ∧
      (∀ c, c < exact.length → c ≠ index →
        Tessella.Exact.P2.sameSeam left exact[c]! = true → c = partnerIndex) ∧
      (((index < partnerIndex) ∧
        (⟨left.kind, #[left.a, left.b, right.a, left.c]⟩ : Tessella.Exact.P2.Tile) ∈
          Tessella.Exact.P2.generateTiles radius depth) ∨
       ((partnerIndex < index) ∧
        (⟨right.kind, #[right.a, right.b, left.a, right.c]⟩ : Tessella.Exact.P2.Tile) ∈
          Tessella.Exact.P2.generateTiles radius depth)) := by
  classical
  let exact := Tessella.Exact.P2.generateHalves radius depth
  let legacy := legacyHalves (radius : ℝ) depth
  have hrR : (radius : ℝ) ≠ 0 := by exact_mod_cast hr
  have hlens : exact.length = legacy.length :=
    generateHalves_length_eq_legacy radius depth
  have hlegacy : index < legacy.length := hindex.trans_eq hlens
  let tri := legacy.get ⟨index, hlegacy⟩
  have hcorrI := generateHalves_at_corresponds_legacy radius depth index hindex
  have htri : tri ∈ legacy := List.get_mem _ _
  have htriLevels : tri ∈ Tessella.Proofs.triangleLevels
      (fun x => Tessella.Proofs.p2Children x Tessella.Proofs.inverseGoldenRatio)
      (Tessella.Proofs.p2WheelRoots (radius : ℝ) 0) depth := by
    rw [← legacyHalves_eq_wheel_levels]
    exact htri
  have hinsideLegacy : ∃ p, (p = tri.b ∨ p = tri.c) ∧
      Tessella.Proofs.squaredDistance p Tessella.Proofs.wheelOrigin ≤
        (9 / 10 * (radius : ℝ)) ^ 2 := by
    rcases hinside with hb | hc
    · refine ⟨tri.b, Or.inl rfl, ?_⟩
      have hbeq : Zeta10.toComplexHom (exact[index]).b = ofPoint tri.b := by
        simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle, exact, legacy, tri] using
          congrArg Tessella.Exact.P2.Half.b hcorrI
      rw [← normSq_ofPoint, ← hbeq]
      exact hb
    · refine ⟨tri.c, Or.inr rfl, ?_⟩
      have hceq : Zeta10.toComplexHom (exact[index]).c = ofPoint tri.c := by
        simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle, exact, legacy, tri] using
          congrArg Tessella.Exact.P2.Half.c hcorrI
      rw [← normSq_ofPoint, ← hceq]
      exact hc
  obtain ⟨p, hp, hpInside⟩ := hinsideLegacy
  obtain ⟨partner, hpartner, hne, hordered, hunique⟩ :=
    Tessella.Proofs.p2_wheel_interior_disk_has_unique_partner
      (radius : ℝ) 0 hrR depth tri p htriLevels hp hpInside
  have hpartnerLegacy : partner ∈ legacy := by
    simpa [legacy] using
      (legacyHalves_eq_wheel_levels (radius : ℝ) depth).symm ▸ hpartner
  obtain ⟨⟨partnerIndex, hpartnerIndex⟩, rfl⟩ := List.mem_iff_get.mp hpartnerLegacy
  have hpartnerExact : partnerIndex < exact.length := by
    simpa [hlens] using hpartnerIndex
  have hcorrP := generateHalves_at_corresponds_legacy radius depth partnerIndex hpartnerExact
  have hneIndex : partnerIndex ≠ index := by
    intro heq
    apply hne
    simp [tri, heq]
  have hkind : exact[partnerIndex].kind = exact[index].kind := by
    have hk := congrArg Tessella.Exact.P2.Half.kind hcorrP
    have hi := congrArg Tessella.Exact.P2.Half.kind hcorrI
    calc
      exact[partnerIndex].kind =
          Tessella.Exact.P2.Kind.ofBool (legacy.get ⟨partnerIndex, hpartnerIndex⟩).kind := by
            simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle, exact, legacy, hlens] using hk
      _ = Tessella.Exact.P2.Kind.ofBool tri.kind := by rw [hordered.1]
      _ = exact[index].kind := by
            simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle, exact, legacy, tri, hlens] using hi.symm
  have hopposite :
      Tessella.Proofs.signedArea
        (Zeta10.toComplexHom exact[index].a) (Zeta10.toComplexHom exact[index].b)
        (Zeta10.toComplexHom exact[index].c) *
      Tessella.Proofs.signedArea
        (Zeta10.toComplexHom exact[partnerIndex].a) (Zeta10.toComplexHom exact[index].b)
        (Zeta10.toComplexHom exact[index].c) < 0 := by
    have haI : Zeta10.toComplexHom exact[index].a = ofPoint tri.a := by
      simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle, exact, legacy, tri] using
        congrArg Tessella.Exact.P2.Half.a hcorrI
    have hbI : Zeta10.toComplexHom exact[index].b = ofPoint tri.b := by
      simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle, exact, legacy, tri] using
        congrArg Tessella.Exact.P2.Half.b hcorrI
    have hcI : Zeta10.toComplexHom exact[index].c = ofPoint tri.c := by
      simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle, exact, legacy, tri] using
        congrArg Tessella.Exact.P2.Half.c hcorrI
    have haP : Zeta10.toComplexHom exact[partnerIndex].a =
        ofPoint (legacy.get ⟨partnerIndex, hpartnerIndex⟩).a := by
      simpa [toHalf, Tessella.Exact.P2.Half.map, ofTriangle, exact, legacy] using
        congrArg Tessella.Exact.P2.Half.a hcorrP
    rw [haI, hbI, hcI, haP, signedArea_ofPoint, signedArea_ofPoint]
    exact Tessella.Proofs.p2_wheel_partner_opposite_sides (radius : ℝ) 0 hrR depth
      tri (legacy.get ⟨partnerIndex, hpartnerIndex⟩) htriLevels hpartner hne.symm hordered
  have hsame : Tessella.Exact.P2.sameSeam exact[index]! exact[partnerIndex]! = true := by
    have h := legacy_sameSeam_at_to_exact radius depth index partnerIndex hindex hpartnerExact
      (by simpa [legacy, tri, hlens] using hordered.1)
      (Or.inl hordered.2)
    simpa [exact, hindex, hpartnerExact] using h
  have huniqAt : ∀ c, c < exact.length → c ≠ index →
      Tessella.Exact.P2.sameSeam exact[index]! exact[c]! = true → c = partnerIndex := by
    intro c hc hcne hseam
    have hseam' : Tessella.Exact.P2.sameSeam
        (exact.get ⟨index, hindex⟩) (exact.get ⟨c, hc⟩) = true := by
      simpa [exact, hindex, hc] using hseam
    have hseg := exact_sameSeam_at_to_legacy radius depth index c hindex hc hseam'
    have hmem : legacy.get ⟨c, hc.trans_eq hlens⟩ ∈
        Tessella.Proofs.triangleLevels
          (fun x => Tessella.Proofs.p2Children x Tessella.Proofs.inverseGoldenRatio)
          (Tessella.Proofs.p2WheelRoots (radius : ℝ) 0) depth := by
      rw [← legacyHalves_eq_wheel_levels]
      simp [legacy]
    rcases hunique _ hmem hseg with heq | heq
    · exact (hcne ((legacyHalves_nodup (radius : ℝ) depth hrR).getElem_inj_iff.mp
        (by simpa [legacy, tri] using heq))).elim
    · exact (legacyHalves_nodup (radius : ℝ) depth hrR).getElem_inj_iff.mp
        (by simpa [legacy] using heq)
  have hfast : Tessella.Exact.P2.partnerIndexFast exact index = some partnerIndex := by
    rw [Tessella.Exact.P2.partnerIndexFast_eq_spec, Tessella.Exact.P2.partnerIndex,
      partnerCandidates_eq_singleton_of_unique exact index partnerIndex hpartnerExact hneIndex
        hsame huniqAt]
  refine ⟨partnerIndex, hpartnerExact, hneIndex, hkind, hopposite, ?_, ?_⟩
  · intro c hc hcne hseam
    exact huniqAt c hc hcne (by simpa [exact, hindex] using hseam)
  by_cases horder : index < partnerIndex
  · left
    refine ⟨horder, ?_⟩
    have htile := Tessella.Exact.P2.mergeHalvesBy_contains_pair exact
      (Tessella.Exact.P2.partnerIndexFast exact)
      index partnerIndex hindex hpartnerExact hfast horder
    simpa [Tessella.Exact.P2.generateTiles, Tessella.Exact.P2.mergeHalves_eq_list,
      exact, hindex, hpartnerExact] using htile
  · have hreverse : partnerIndex < index := by omega
    have hsameRev : Tessella.Exact.P2.sameSeam exact[partnerIndex]! exact[index]! = true := by
      have h := legacy_sameSeam_at_to_exact radius depth partnerIndex index hpartnerExact hindex
        (by simpa [legacy, tri, hlens] using hordered.1.symm)
        (Or.inl ⟨hordered.2.1.symm, hordered.2.2.symm⟩)
      simpa [exact, hindex, hpartnerExact] using h
    have huniqRev : ∀ c, c < exact.length → c ≠ partnerIndex →
        Tessella.Exact.P2.sameSeam exact[partnerIndex]! exact[c]! = true → c = index := by
      intro c hc hcne hseam
      have hseam' : Tessella.Exact.P2.sameSeam
          (exact.get ⟨partnerIndex, hpartnerExact⟩) (exact.get ⟨c, hc⟩) = true := by
        simpa [exact, hpartnerExact, hc] using hseam
      have hseg := exact_sameSeam_at_to_legacy radius depth partnerIndex c hpartnerExact hc hseam'
      have hseg' : Tessella.Proofs.SameSeamSegment tri (legacy.get ⟨c, hc.trans_eq hlens⟩) := by
        unfold Tessella.Proofs.SameSeamSegment at hseg ⊢
        rcases hordered.2 with ⟨hb, hc'⟩
        rcases hseg with ⟨hpb, hpc⟩ | ⟨hpc, hpb⟩
        · exact Or.inl ⟨hb.trans hpb, hc'.trans hpc⟩
        · exact Or.inr ⟨hb.trans hpc, hc'.trans hpb⟩
      have hmem : legacy.get ⟨c, hc.trans_eq hlens⟩ ∈
          Tessella.Proofs.triangleLevels
            (fun x => Tessella.Proofs.p2Children x Tessella.Proofs.inverseGoldenRatio)
            (Tessella.Proofs.p2WheelRoots (radius : ℝ) 0) depth := by
        rw [← legacyHalves_eq_wheel_levels]
        simp [legacy]
      rcases hunique _ hmem hseg' with heq | heq
      · exact (legacyHalves_nodup (radius : ℝ) depth hrR).getElem_inj_iff.mp
          (by simpa [legacy, tri] using heq)
      · exact (hcne ((legacyHalves_nodup (radius : ℝ) depth hrR).getElem_inj_iff.mp
          (by simpa [legacy] using heq))).elim
    have hfastRev : Tessella.Exact.P2.partnerIndexFast exact partnerIndex = some index := by
      rw [Tessella.Exact.P2.partnerIndexFast_eq_spec, Tessella.Exact.P2.partnerIndex,
        partnerCandidates_eq_singleton_of_unique exact partnerIndex index hindex hneIndex.symm
          hsameRev huniqRev]
    right
    refine ⟨hreverse, ?_⟩
    have htile := Tessella.Exact.P2.mergeHalvesBy_contains_pair exact
      (Tessella.Exact.P2.partnerIndexFast exact)
      partnerIndex index hpartnerExact hindex hfastRev hreverse
    simpa [Tessella.Exact.P2.generateTiles, Tessella.Exact.P2.mergeHalves_eq_list,
      exact, hindex, hpartnerExact] using htile

private theorem normSq_zeta_pow (k : Nat) : Complex.normSq (ζ ^ k) = 1 := by
  have h1 : Complex.normSq ζ = 1 := by
    rw [← unit_pi_div_five, unit, ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I]
    norm_num
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Complex.normSq_mul, ih, h1, one_mul]

/-- The closed-disk pairing theorem extends to every exact 36° rotation {name}`k`:
multiplying by {lit}`ζ₁₀ ^ k` preserves distance to the origin and commutes with
subdivision and merging. -/
theorem generateTilesRotated_pairs_closed_disk_half
    (k : Nat) (radius : Int) (depth index : Nat)
    (hindex : index < (Tessella.Exact.P2.generateHalvesRotated k radius depth).length)
    (hr : radius ≠ 0)
    (hinside :
      Complex.normSq (Zeta10.toComplexHom
        ((Tessella.Exact.P2.generateHalvesRotated k radius depth)[index]).b) ≤
        (9 / 10 * (radius : ℝ)) ^ 2 ∨
      Complex.normSq (Zeta10.toComplexHom
        ((Tessella.Exact.P2.generateHalvesRotated k radius depth)[index]).c) ≤
        (9 / 10 * (radius : ℝ)) ^ 2) :
    let rot := Tessella.Exact.P2.generateHalvesRotated k radius depth
    let left := rot[index]
    ∃ partnerIndex, ∃ hpartner : partnerIndex < rot.length,
      let right := rot[partnerIndex]
      partnerIndex ≠ index ∧
      right.kind = left.kind ∧
      (((index < partnerIndex) ∧
        (⟨left.kind, #[left.a, left.b, right.a, left.c]⟩ : Tessella.Exact.P2.Tile) ∈
          Tessella.Exact.P2.mergeHalves rot) ∨
       ((partnerIndex < index) ∧
        (⟨right.kind, #[right.a, right.b, left.a, right.c]⟩ : Tessella.Exact.P2.Tile) ∈
          Tessella.Exact.P2.mergeHalves rot)) := by
  have hrotEq := Tessella.Exact.P2.generateHalvesRotated_eq_map k radius depth
  have hlen : (Tessella.Exact.P2.generateHalvesRotated k radius depth).length =
      (Tessella.Exact.P2.generateHalves radius depth).length := by
    rw [hrotEq, List.length_map]
  have hindex0 : index < (Tessella.Exact.P2.generateHalves radius depth).length :=
    hindex.trans_eq hlen
  have hget : ∀ (j : Nat) (hj : j < (Tessella.Exact.P2.generateHalvesRotated k radius depth).length),
      (Tessella.Exact.P2.generateHalvesRotated k radius depth)[j] =
        Tessella.Exact.P2.Half.rotate k
          ((Tessella.Exact.P2.generateHalves radius depth)[j]'(hj.trans_eq hlen)) := by
    intro j hj
    have := List.getElem_map (f := Tessella.Exact.P2.Half.rotate k)
      (l := Tessella.Exact.P2.generateHalves radius depth) (i := j)
      (h := by simpa [hrotEq] using hj)
    simp [hrotEq]
  have hinside0 :
      Complex.normSq (Zeta10.toComplexHom
        ((Tessella.Exact.P2.generateHalves radius depth)[index]'hindex0).b) ≤
        (9 / 10 * (radius : ℝ)) ^ 2 ∨
      Complex.normSq (Zeta10.toComplexHom
        ((Tessella.Exact.P2.generateHalves radius depth)[index]'hindex0).c) ≤
        (9 / 10 * (radius : ℝ)) ^ 2 := by
    rcases hinside with hb | hc
    · left
      rw [hget index hindex] at hb
      simpa [Tessella.Exact.P2.Half.rotate, Tessella.Exact.P2.Half.map,
        Complex.normSq_mul, normSq_zeta_pow] using hb
    · right
      rw [hget index hindex] at hc
      simpa [Tessella.Exact.P2.Half.rotate, Tessella.Exact.P2.Half.map,
        Complex.normSq_mul, normSq_zeta_pow] using hc
  obtain ⟨partnerIndex, hpartner0, hne, hkind, _, _, hmem⟩ :=
    generateTiles_pairs_closed_disk_half radius depth index hindex0 hr hinside0
  have hpartner : partnerIndex < (Tessella.Exact.P2.generateHalvesRotated k radius depth).length :=
    hpartner0.trans_eq hlen.symm
  refine ⟨partnerIndex, hpartner, hne, ?_, ?_⟩
  · rw [hget index hindex, hget partnerIndex hpartner]
    simpa [Tessella.Exact.P2.Half.rotate, Tessella.Exact.P2.Half.map] using hkind
  · rw [Tessella.Exact.P2.mergeHalves_generateHalvesRotated]
    rcases hmem with ⟨hord, htile⟩ | ⟨hord, htile⟩
    · left
      refine ⟨hord, ?_⟩
      have hmap : Tessella.Exact.P2.Tile.rotate k
          ⟨(Tessella.Exact.P2.generateHalves radius depth)[index].kind,
            #[(Tessella.Exact.P2.generateHalves radius depth)[index].a,
              (Tessella.Exact.P2.generateHalves radius depth)[index].b,
              (Tessella.Exact.P2.generateHalves radius depth)[partnerIndex].a,
              (Tessella.Exact.P2.generateHalves radius depth)[index].c]⟩ ∈
          (Tessella.Exact.P2.generateTiles radius depth).map (Tessella.Exact.P2.Tile.rotate k) :=
        Array.mem_map.mpr ⟨_, htile, rfl⟩
      rw [hget index hindex, hget partnerIndex hpartner]
      simpa [Tessella.Exact.P2.Tile.rotate, Tessella.Exact.P2.Half.rotate,
        Tessella.Exact.P2.Half.map] using hmap
    · right
      refine ⟨hord, ?_⟩
      have hmap : Tessella.Exact.P2.Tile.rotate k
          ⟨(Tessella.Exact.P2.generateHalves radius depth)[partnerIndex].kind,
            #[(Tessella.Exact.P2.generateHalves radius depth)[partnerIndex].a,
              (Tessella.Exact.P2.generateHalves radius depth)[partnerIndex].b,
              (Tessella.Exact.P2.generateHalves radius depth)[index].a,
              (Tessella.Exact.P2.generateHalves radius depth)[partnerIndex].c]⟩ ∈
          (Tessella.Exact.P2.generateTiles radius depth).map (Tessella.Exact.P2.Tile.rotate k) :=
        Array.mem_map.mpr ⟨_, htile, rfl⟩
      rw [hget index hindex, hget partnerIndex hpartner]
      simpa [Tessella.Exact.P2.Tile.rotate, Tessella.Exact.P2.Half.rotate,
        Tessella.Exact.P2.Half.map] using hmap

end Tessella.Proofs.ExactP2
