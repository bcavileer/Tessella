module

public import TessellaComplex.Zeta10
public import TessellaExact.P2
public import TessellaComplex.P2Bridge
public import TessellaProofs.WheelEdges

/-!
# Exact P2 correspondence

This module proves that the executable `TessellaExact.P2` generator maps to
the Complex P2 model through the single `Zeta10 →+* ℂ` ring homomorphism.
-/

@[expose] public section

namespace TessellaComplex.ExactP2

open TessellaExact
open TessellaComplex.P2

/-- Interpret an exact half in the ideal Complex P2 model. -/
noncomputable def toHalf (half : TessellaExact.P2.Half) : TessellaComplex.P2.Triangle :=
  ⟨half.kind, Zeta10.toComplexHom half.a, Zeta10.toComplexHom half.b,
    Zeta10.toComplexHom half.c⟩

theorem toHalf_injective : Function.Injective toHalf := by
  intro left right h
  cases left
  cases right
  simp only [toHalf, Triangle.mk.injEq] at h
  rcases h with ⟨rfl, ha, hb, hc⟩
  have ha' := Zeta10.toComplexHom_injective ha
  have hb' := Zeta10.toComplexHom_injective hb
  have hc' := Zeta10.toComplexHom_injective hc
  simp [ha', hb', hc']

theorem exact_sameSeam_to_legacy
    (exactLeft exactRight : TessellaExact.P2.Half)
    (legacyLeft legacyRight : TessellaProofs.Triangle)
    (hleft : toHalf exactLeft = ofTriangle legacyLeft)
    (hright : toHalf exactRight = ofTriangle legacyRight)
    (hs : TessellaExact.P2.sameSeam exactLeft exactRight = true) :
    TessellaProofs.SameSeamSegment legacyLeft legacyRight := by
  simp only [TessellaExact.P2.sameSeam, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hs
  have hbl := congrArg TessellaComplex.P2.Triangle.b hleft
  have hcl := congrArg TessellaComplex.P2.Triangle.c hleft
  have hbr := congrArg TessellaComplex.P2.Triangle.b hright
  have hcr := congrArg TessellaComplex.P2.Triangle.c hright
  rcases hs with ⟨_, hdirect | hreverse⟩
  · rcases hdirect with ⟨hb, hc⟩
    rw [TessellaProofs.SameSeamSegment]
    apply Or.inl
    refine ⟨ofPoint_injective ?_, ofPoint_injective ?_⟩
    · simpa [toHalf, ofTriangle] using
        hbl.symm.trans ((congrArg Zeta10.toComplexHom hb).trans hbr)
    · simpa [toHalf, ofTriangle] using
        hcl.symm.trans ((congrArg Zeta10.toComplexHom hc).trans hcr)
  · rcases hreverse with ⟨hb, hc⟩
    rw [TessellaProofs.SameSeamSegment]
    apply Or.inr
    refine ⟨ofPoint_injective ?_, ofPoint_injective ?_⟩
    · simpa [toHalf, ofTriangle] using
        hbl.symm.trans ((congrArg Zeta10.toComplexHom hb).trans hcr)
    · simpa [toHalf, ofTriangle] using
        hcl.symm.trans ((congrArg Zeta10.toComplexHom hc).trans hbr)

theorem legacy_sameSeam_to_exact
    (exactLeft exactRight : TessellaExact.P2.Half)
    (legacyLeft legacyRight : TessellaProofs.Triangle)
    (hleft : toHalf exactLeft = ofTriangle legacyLeft)
    (hright : toHalf exactRight = ofTriangle legacyRight)
    (hkind : legacyLeft.kind = legacyRight.kind)
    (hs : TessellaProofs.SameSeamSegment legacyLeft legacyRight) :
    TessellaExact.P2.sameSeam exactLeft exactRight = true := by
  have hbl := congrArg TessellaComplex.P2.Triangle.b hleft
  have hcl := congrArg TessellaComplex.P2.Triangle.c hleft
  have hbr := congrArg TessellaComplex.P2.Triangle.b hright
  have hcr := congrArg TessellaComplex.P2.Triangle.c hright
  have hkind' := congrArg TessellaComplex.P2.Triangle.kind hleft
  have hkind'' := congrArg TessellaComplex.P2.Triangle.kind hright
  simp only [TessellaExact.P2.sameSeam, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · have hkL : exactLeft.kind = legacyLeft.kind := by
      simpa [toHalf, ofTriangle] using hkind'
    have hkR : exactRight.kind = legacyRight.kind := by
      simpa [toHalf, ofTriangle] using hkind''
    exact (hkL.trans hkind).trans hkR.symm
  rw [TessellaProofs.SameSeamSegment] at hs
  rcases hs with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · left
    constructor
    · exact Zeta10.toComplexHom_injective
        (by simpa [toHalf, ofTriangle] using
          hbl.trans ((congrArg (ofPoint) hb).trans hbr.symm))
    · exact Zeta10.toComplexHom_injective
        (by simpa [toHalf, ofTriangle] using
          hcl.trans ((congrArg ofPoint hc).trans hcr.symm))
  · right
    constructor
    · exact Zeta10.toComplexHom_injective
        (by simpa [toHalf, ofTriangle] using
          hbl.trans ((congrArg ofPoint hb).trans hcr.symm))
    · exact Zeta10.toComplexHom_injective
        (by simpa [toHalf, ofTriangle] using
          hcl.trans ((congrArg ofPoint hc).trans hbr.symm))

/-- The exact split parameter is the inverse golden ratio. -/
theorem toComplex_inverseGoldenRatio :
    Zeta10.toComplexHom TessellaExact.P2.inverseGoldenRatio =
      (Real.goldenRatio⁻¹ : ℂ) := by
  rw [TessellaExact.P2.inverseGoldenRatio]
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
    Zeta10.toComplexHom (TessellaExact.P2.lineMap a b) =
      TessellaComplex.P2.lineMap (Zeta10.toComplexHom a) (Zeta10.toComplexHom b)
        Real.goldenRatio⁻¹ := by
  have hlinear : TessellaExact.P2.lineMap a b =
      Zeta10.add a (Zeta10.mul TessellaExact.P2.inverseGoldenRatio
        (Zeta10.sub b a)) := by
    cases a
    cases b
    rw [TessellaExact.P2.inverseGoldenRatio_coeffs]
    apply Zeta10.ext <;> simp [TessellaExact.P2.lineMap,
      Zeta10.mul, Zeta10.sub, Zeta10.add]
    all_goals ring
  rw [hlinear]
  change Zeta10.toComplex (Zeta10.add a
      (Zeta10.mul TessellaExact.P2.inverseGoldenRatio (Zeta10.sub b a))) = _
  rw [Zeta10.toComplex_add, Zeta10.toComplex_mul, Zeta10.toComplex_sub]
  have ht : Zeta10.toComplex TessellaExact.P2.inverseGoldenRatio =
      (Real.goldenRatio⁻¹ : ℂ) := by
    simpa [Zeta10.toComplexHom] using toComplex_inverseGoldenRatio
  rw [ht]
  simp [TessellaComplex.P2.lineMap, Zeta10.toComplexHom]
  ring

/-- One exact P2 substitution step is exactly the Complex branch. -/
theorem children_correspond (half : TessellaExact.P2.Half) :
    (TessellaExact.P2.children half).map toHalf =
      TessellaComplex.P2.children (toHalf half) Real.goldenRatio⁻¹ := by
  cases half with
  | mk kind a b c =>
    cases kind <;>
      simp [TessellaExact.P2.children, TessellaComplex.P2.children, toHalf,
        toComplex_lineMap]

/-- `ℤ[ζ₁₀]` wheel axes are powers of the Complex root. -/
theorem wheel_axis (radius : Int) (i : Nat) :
    Zeta10.toComplexHom
      (Zeta10.scale (Zeta10.pow Zeta10.zeta (2 * i)) radius) =
        ray (radius : ℝ) (2 * Real.pi * (i : ℝ) / 5) := by
  have hscale : Zeta10.scale (Zeta10.pow Zeta10.zeta (2 * i)) radius =
      Zeta10.mul (Zeta10.ofInt radius) (Zeta10.pow Zeta10.zeta (2 * i)) := by
    let p := Zeta10.pow Zeta10.zeta (2 * i)
    cases p
    apply Zeta10.ext <;> simp [Zeta10.scale, Zeta10.ofInt, Zeta10.mul]
  rw [hscale]
  have hr := Zeta10.toComplexHom_ofInt radius
  have hp := Zeta10.toComplexHom_powRaw Zeta10.zeta (2 * i)
  rw [Zeta10.toComplexHom_mulRaw, hr, hp, Zeta10.toComplexHom_zeta]
  have hu : unit (2 * Real.pi * (i : ℝ) / 5) = ζ ^ (2 * i) := by
    rw [show 2 * Real.pi * (i : ℝ) / 5 =
      ((2 * i : ℕ) : ℝ) * (Real.pi / 5) by push_cast; ring,
      unit_nat_mul, unit_pi_div_five]
  simp [ray, hu]

/-- One exact wheel seed agrees with the Complex wheel seed. -/
theorem wheelHalf_correspond (radius : Int) (i : Fin 5) (positive : Bool) :
    toHalf (TessellaExact.P2.wheelHalf radius i positive) =
      wheelTriangle (radius : ℝ) 0 i positive := by
  have hzeta : Zeta10.toComplexHom (Zeta10.pow Zeta10.zeta 9) = ζ⁻¹ := by
    have hp := Zeta10.toComplexHom_pow Zeta10.zeta 9
    rw [Zeta10.toComplexHom_zeta] at hp
    calc
      Zeta10.toComplexHom (Zeta10.pow Zeta10.zeta 9) = ζ ^ 9 := hp
      _ = ζ⁻¹ := by
        calc
          ζ ^ 9 = ζ ^ 9 * 1 := by ring
          _ = ζ ^ 9 * (ζ * ζ⁻¹) := by rw [mul_inv_cancel₀
              (zeta_isPrimitiveRoot.ne_zero (by norm_num))]
          _ = ζ ^ 10 * ζ⁻¹ := by ring
          _ = ζ⁻¹ := by rw [zeta_wheel_closes]; ring
  cases positive
  · simp [TessellaExact.P2.wheelHalf, toHalf, wheelTriangle, wheel_axis, hzeta,
      Zeta10.toComplexHom_zero, Zeta10.toComplexHom.map_mul]
  · simp [TessellaExact.P2.wheelHalf, toHalf, wheelTriangle, wheel_axis,
      Zeta10.toComplexHom_zeta, Zeta10.toComplexHom_zero,
      Zeta10.toComplexHom.map_mul]

/-- Natural-indexed wrapper for the concrete executable wheel. -/
theorem wheelHalf_correspond_nat (radius : Int) (i : Nat) (hi : i < 5)
    (positive : Bool) :
    toHalf (TessellaExact.P2.wheelHalf radius i positive) =
      wheelTriangle (radius : ℝ) 0 ⟨i, hi⟩ positive :=
  wheelHalf_correspond radius ⟨i, hi⟩ positive

/-- The ideal Complex counterpart of the executable five-axis seed list. -/
noncomputable def modelWheel (radius : ℝ) : List Triangle :=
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
    (TessellaExact.P2.initialWheel radius).map toHalf =
      modelWheel (radius : ℝ) := by
  simp only [TessellaExact.P2.initialWheel, modelWheel, List.map_cons, List.map_nil]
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
theorem subdivide_correspond (halves : List TessellaExact.P2.Half) :
    (TessellaExact.P2.subdivide halves).map toHalf =
      (halves.map toHalf).flatMap (fun tri =>
        TessellaComplex.P2.children tri Real.goldenRatio⁻¹) := by
  induction halves with
  | nil => rfl
  | cons half rest ih =>
      simp only [TessellaExact.P2.subdivide, List.flatMap_cons, List.map_append]
      rw [children_correspond]
      change children (toHalf half) Real.goldenRatio⁻¹ ++
          (TessellaExact.P2.subdivide rest).map toHalf =
        children (toHalf half) Real.goldenRatio⁻¹ ++
          (rest.map toHalf).flatMap
            (fun tri => TessellaComplex.P2.children tri Real.goldenRatio⁻¹)
      rw [ih]

/-- Recursive ideal subdivision used by the correspondence statement. -/
noncomputable def modelHalves (radius : ℝ) : Nat → List Triangle
  | 0 => modelWheel radius
  | n + 1 => (modelHalves radius n).flatMap
      (fun tri => TessellaComplex.P2.children tri Real.goldenRatio⁻¹)

noncomputable def legacyWheel (radius : ℝ) : List TessellaProofs.Triangle :=
  [TessellaProofs.p2WheelTriangle radius 0 0 false,
    TessellaProofs.p2WheelTriangle radius 0 0 true,
    TessellaProofs.p2WheelTriangle radius 0 1 false,
    TessellaProofs.p2WheelTriangle radius 0 1 true,
    TessellaProofs.p2WheelTriangle radius 0 2 false,
    TessellaProofs.p2WheelTriangle radius 0 2 true,
    TessellaProofs.p2WheelTriangle radius 0 3 false,
    TessellaProofs.p2WheelTriangle radius 0 3 true,
    TessellaProofs.p2WheelTriangle radius 0 4 false,
    TessellaProofs.p2WheelTriangle radius 0 4 true]

theorem modelWheel_eq_legacy (radius : ℝ) :
    modelWheel radius = (legacyWheel radius).map ofTriangle := by
  simp [modelWheel, legacyWheel, ← TessellaComplex.P2.ofTriangle_p2Wheel]

noncomputable def legacyHalves (radius : ℝ) : Nat → List TessellaProofs.Triangle
  | 0 => legacyWheel radius
  | n + 1 => (legacyHalves radius n).flatMap
      (fun tri => TessellaProofs.p2Children tri Real.goldenRatio⁻¹)

theorem modelHalves_eq_legacy (radius : ℝ) (depth : Nat) :
    modelHalves radius depth =
      (legacyHalves radius depth).map ofTriangle := by
  induction depth with
  | zero => exact modelWheel_eq_legacy radius
  | succ depth ih =>
      rw [modelHalves, legacyHalves, ih, List.map_flatMap]
      simp [List.flatMap_map, TessellaComplex.P2.ofTriangle_children]

theorem legacyWheel_eq_wheelRoots (radius : ℝ) :
    legacyWheel radius =
      TessellaProofs.p2WheelRoots radius 0 := by
    unfold legacyWheel TessellaProofs.p2WheelRoots
      TessellaProofs.p2WheelIndices
    have hrange : List.range 5 = [0, 1, 2, 3, 4] := by decide
    rw [hrange]
    rfl

theorem legacyHalves_eq_triangleLevels (radius : ℝ) (depth : Nat) :
    legacyHalves radius depth =
      TessellaProofs.triangleLevels
        (fun tri => TessellaProofs.p2Children tri Real.goldenRatio⁻¹)
        (TessellaProofs.p2WheelRoots radius 0) depth := by
  induction depth with
  | zero => exact legacyWheel_eq_wheelRoots radius
  | succ depth ih =>
      rw [legacyHalves, ih, TessellaProofs.triangleLevels]

theorem inverseGoldenRatio_eq_real :
    TessellaProofs.inverseGoldenRatio = Real.goldenRatio⁻¹ := by
  have hgold : TessellaProofs.goldenRatio = Real.goldenRatio := by
    have ht := TessellaProofs.golden_ratio_properties.1
    have htsq := TessellaProofs.golden_ratio_properties.2.2.1
    have hrsq := Real.goldenRatio_sq
    have hrpos := Real.goldenRatio_pos
    have hprod :
        (TessellaProofs.goldenRatio - Real.goldenRatio) *
          (TessellaProofs.goldenRatio + Real.goldenRatio - 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hprod with h | h <;> linarith
  simp [TessellaProofs.inverseGoldenRatio, one_div, hgold]

theorem legacyHalves_eq_wheel_levels (radius : ℝ) (depth : Nat) :
    legacyHalves radius depth =
      TessellaProofs.triangleLevels
        (fun tri => TessellaProofs.p2Children tri
          TessellaProofs.inverseGoldenRatio)
        (TessellaProofs.p2WheelRoots radius 0) depth := by
  rw [legacyHalves_eq_triangleLevels, inverseGoldenRatio_eq_real]

/-- Every finite exact executable half agrees through the ring homomorphism
    with the recursive Complex P2 model. -/
theorem generateHalves_correspond (radius : Int) (depth : Nat) :
    (TessellaExact.P2.generateHalves radius depth).map toHalf =
      modelHalves (radius : ℝ) depth := by
  induction depth with
  | zero =>
      simpa [TessellaExact.P2.generateHalves, modelHalves] using
        initialWheel_correspond radius
  | succ depth ih =>
      rw [TessellaExact.P2.generateHalves, modelHalves, subdivide_correspond, ih]

/-- The exact executable wheel is mapped to the legacy model whose finite-patch
    theorems are already established. -/
theorem generateHalves_corresponds_legacy (radius : Int) (depth : Nat) :
    (TessellaExact.P2.generateHalves radius depth).map toHalf =
      (legacyHalves (radius : ℝ) depth).map ofTriangle := by
  rw [generateHalves_correspond, modelHalves_eq_legacy]

theorem generateHalves_length_eq_legacy (radius : Int) (depth : Nat) :
    (TessellaExact.P2.generateHalves radius depth).length =
      (legacyHalves (radius : ℝ) depth).length := by
  have h := congrArg List.length (generateHalves_corresponds_legacy radius depth)
  simpa using h

theorem generateHalves_at_corresponds_legacy
    (radius : Int) (depth index : Nat)
    (hindex : index < (TessellaExact.P2.generateHalves radius depth).length) :
    toHalf ((TessellaExact.P2.generateHalves radius depth).get
      ⟨index, hindex⟩) =
      ofTriangle ((legacyHalves (radius : ℝ) depth).get
        ⟨index, hindex.trans_eq
          (generateHalves_length_eq_legacy radius depth)⟩) := by
  have hcorr := generateHalves_corresponds_legacy radius depth
  have hlength := (List.ext_get_iff.mp hcorr).1
  have hmap : index < ((TessellaExact.P2.generateHalves radius depth).map toHalf).length := by
    simpa using hindex
  have hlegacy : index < ((legacyHalves (radius : ℝ) depth).map ofTriangle).length := by
    rw [← hlength]
    exact hmap
  have hget := (List.ext_get_iff.mp hcorr).2 index hmap hlegacy
  simpa [List.getElem_map] using hget

theorem legacyHalves_nodup (radius : ℝ) (depth : Nat)
    (hr : radius ≠ 0) : (legacyHalves radius depth).Nodup := by
  rw [legacyHalves_eq_wheel_levels]
  exact TessellaProofs.p2_wheel_levels_nodup radius 0 hr depth

theorem exact_sameSeam_at_to_legacy
    (radius : Int) (depth : Nat) (left right : Nat)
    (hl : left < (TessellaExact.P2.generateHalves radius depth).length)
    (hr : right < (TessellaExact.P2.generateHalves radius depth).length)
    (hs : TessellaExact.P2.sameSeam
      ((TessellaExact.P2.generateHalves radius depth).get ⟨left, hl⟩)
      ((TessellaExact.P2.generateHalves radius depth).get ⟨right, hr⟩) = true) :
    TessellaProofs.SameSeamSegment
      ((legacyHalves (radius : ℝ) depth).get
        ⟨left, hl.trans_eq (generateHalves_length_eq_legacy radius depth)⟩)
      ((legacyHalves (radius : ℝ) depth).get
        ⟨right, hr.trans_eq (generateHalves_length_eq_legacy radius depth)⟩) :=
  exact_sameSeam_to_legacy
    ((TessellaExact.P2.generateHalves radius depth).get ⟨left, hl⟩)
    ((TessellaExact.P2.generateHalves radius depth).get ⟨right, hr⟩)
    _
    _
    (generateHalves_at_corresponds_legacy radius depth left hl)
    (generateHalves_at_corresponds_legacy radius depth right hr) hs

theorem legacy_sameSeam_at_to_exact
    (radius : Int) (depth : Nat) (left right : Nat)
    (hl : left < (TessellaExact.P2.generateHalves radius depth).length)
    (hr : right < (TessellaExact.P2.generateHalves radius depth).length)
    (hkind : ((legacyHalves (radius : ℝ) depth).get
      ⟨left, hl.trans_eq (generateHalves_length_eq_legacy radius depth)⟩).kind =
      ((legacyHalves (radius : ℝ) depth).get
        ⟨right, hr.trans_eq (generateHalves_length_eq_legacy radius depth)⟩).kind)
    (hs : TessellaProofs.SameSeamSegment
      ((legacyHalves (radius : ℝ) depth).get
        ⟨left, hl.trans_eq (generateHalves_length_eq_legacy radius depth)⟩)
      ((legacyHalves (radius : ℝ) depth).get
        ⟨right, hr.trans_eq (generateHalves_length_eq_legacy radius depth)⟩)) :
    TessellaExact.P2.sameSeam
      ((TessellaExact.P2.generateHalves radius depth).get ⟨left, hl⟩)
      ((TessellaExact.P2.generateHalves radius depth).get ⟨right, hr⟩) = true :=
  legacy_sameSeam_to_exact
    ((TessellaExact.P2.generateHalves radius depth).get ⟨left, hl⟩)
    ((TessellaExact.P2.generateHalves radius depth).get ⟨right, hr⟩)
    _
    _
    (generateHalves_at_corresponds_legacy radius depth left hl)
    (generateHalves_at_corresponds_legacy radius depth right hr) hkind hs

theorem mem_has_get_index {α : Type} (list : List α) (value : α)
    (h : value ∈ list) : ∃ index, ∃ hindex : index < list.length,
      list.get ⟨index, hindex⟩ = value := by
  induction list with
  | nil => simp at h
  | cons head tail ih =>
      rcases List.mem_cons.mp h with rfl | htail
      · exact ⟨0, by simp, rfl⟩
      · obtain ⟨index, hindex, hget⟩ := ih htail
        exact ⟨index + 1, by simpa using Nat.succ_lt_succ hindex,
          by simpa [List.get] using hget⟩

/-- For an unpruned exact finite-level P2 half with a seam endpoint in the
    closed inner disk, the executable merger finds and emits exactly its unique
    same-kind partner. -/
theorem generateTiles_pairs_closed_disk_half
    (radius : Int) (depth index : Nat) (p : TessellaProofs.Point)
    (hindex : index <
      (TessellaExact.P2.generateHalves radius depth).length)
    (hr : (radius : ℝ) ≠ 0)
    (hp : p = ((legacyHalves (radius : ℝ) depth).get
        ⟨index, hindex.trans_eq
          (generateHalves_length_eq_legacy radius depth)⟩).b ∨
      p = ((legacyHalves (radius : ℝ) depth).get
        ⟨index, hindex.trans_eq
          (generateHalves_length_eq_legacy radius depth)⟩).c)
    (hinside : TessellaProofs.squaredDistance p TessellaProofs.wheelOrigin ≤
      (9 / 10 * (radius : ℝ)) ^ 2) :
    ∃ partnerIndex,
      partnerIndex < (TessellaExact.P2.generateHalves radius depth).length ∧
      partnerIndex ≠ index ∧
      (TessellaExact.P2.generateHalves radius depth)[partnerIndex]!.kind =
        (TessellaExact.P2.generateHalves radius depth)[index]!.kind ∧
      TessellaExact.P2.partnerCandidates
        (TessellaExact.P2.generateHalves radius depth) index = [partnerIndex] ∧
      TessellaExact.P2.partnerIndexFast
        (TessellaExact.P2.generateHalves radius depth)
        (TessellaExact.P2.seamBuckets
          (TessellaExact.P2.generateHalves radius depth)) index =
          some partnerIndex ∧
      (((index < partnerIndex) ∧
        (⟨(TessellaExact.P2.generateHalves radius depth)[index]!.kind,
          #[(TessellaExact.P2.generateHalves radius depth)[index]!.a,
            (TessellaExact.P2.generateHalves radius depth)[index]!.b,
            (TessellaExact.P2.generateHalves radius depth)[partnerIndex]!.a,
            (TessellaExact.P2.generateHalves radius depth)[index]!.c]⟩ :
            TessellaExact.P2.Tile) ∈
          TessellaExact.P2.generateTiles radius depth) ∨
       ((partnerIndex < index) ∧
        (⟨(TessellaExact.P2.generateHalves radius depth)[partnerIndex]!.kind,
          #[(TessellaExact.P2.generateHalves radius depth)[partnerIndex]!.a,
            (TessellaExact.P2.generateHalves radius depth)[partnerIndex]!.b,
            (TessellaExact.P2.generateHalves radius depth)[index]!.a,
            (TessellaExact.P2.generateHalves radius depth)[partnerIndex]!.c]⟩ :
            TessellaExact.P2.Tile) ∈
          TessellaExact.P2.generateTiles radius depth)) := by
  classical
  let exact := TessellaExact.P2.generateHalves radius depth
  let legacy := legacyHalves (radius : ℝ) depth
  have hlens : exact.length = legacy.length :=
    generateHalves_length_eq_legacy radius depth
  have hlegacy : index < legacy.length := hindex.trans_eq hlens
  let tri := legacy.get ⟨index, hlegacy⟩
  have htri : tri ∈ legacy := List.get_mem _ _
  have htriLevels : tri ∈ TessellaProofs.triangleLevels
      (fun x => TessellaProofs.p2Children x TessellaProofs.inverseGoldenRatio)
      (TessellaProofs.p2WheelRoots (radius : ℝ) 0) depth := by
    rw [← legacyHalves_eq_wheel_levels]
    exact htri
  obtain ⟨partner, hpartner, hne, hordered, hunique⟩ :=
    TessellaProofs.p2_wheel_interior_disk_has_unique_partner
      (radius : ℝ) 0 hr depth tri p htriLevels hp hinside
  have hpartnerLegacy : partner ∈ legacy := by
    simpa [legacy] using
      (legacyHalves_eq_wheel_levels (radius : ℝ) depth).symm ▸ hpartner
  obtain ⟨partnerIndex, hpartnerIndex, rfl⟩ :=
    mem_has_get_index legacy partner hpartnerLegacy
  have hpartnerExact : partnerIndex < exact.length := by
    simpa [hlens] using hpartnerIndex
  have hneIndex : partnerIndex ≠ index := by
    intro heq
    apply hne
    simpa [tri, heq] using hpartner
  have hkind : (exact.get ⟨partnerIndex, hpartnerExact⟩).kind =
      (exact.get ⟨index, hindex⟩).kind := by
    have hcorrP := generateHalves_at_corresponds_legacy radius depth
      partnerIndex hpartnerExact
    have hcorrI := generateHalves_at_corresponds_legacy radius depth index hindex
    have hk := congrArg TessellaComplex.P2.Triangle.kind hcorrP
    have hi := congrArg TessellaComplex.P2.Triangle.kind hcorrI
    calc
      (exact.get ⟨partnerIndex, hpartnerExact⟩).kind =
          (legacy.get ⟨partnerIndex, hpartnerIndex⟩).kind := by
            simpa [toHalf, ofTriangle, legacy, hlens] using hk
      _ = tri.kind := hordered.1.symm
      _ = (exact.get ⟨index, hindex⟩).kind := by
            simpa [toHalf, ofTriangle, legacy, tri, hlens] using hi.symm
  have hsame : TessellaExact.P2.sameSeam
      (exact.get ⟨index, hindex⟩)
      (exact.get ⟨partnerIndex, hpartnerExact⟩) = true := by
    apply legacy_sameSeam_at_to_exact radius depth index partnerIndex hindex hpartnerExact
    · simpa [legacy, tri, hlens] using hordered.1
    · rw [TessellaProofs.SameSeamSegment]
      exact Or.inl hordered.2
  have hcandidates : TessellaExact.P2.partnerCandidates exact index = [partnerIndex] := by
    apply TessellaExact.P2.list_eq_singleton_of_nodup
    · simpa [TessellaExact.P2.partnerCandidates] using
        List.Nodup.filter _ List.nodup_range
    · simpa [TessellaExact.P2.partnerCandidates, exact, hindex,
        hpartnerExact, hneIndex] using hsame
    · intro candidate hcandidate
      simp only [TessellaExact.P2.partnerCandidates, List.mem_filter,
        List.mem_range, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcandidate
      rcases hcandidate with ⟨hcandidateBound, hcandidateNe, hseam⟩
      have hseam' : TessellaExact.P2.sameSeam
          (exact.get ⟨index, hindex⟩)
          (exact.get ⟨candidate, hcandidateBound⟩) = true := by
        simpa [exact, hindex, hcandidateBound] using hseam
      have hseg := exact_sameSeam_at_to_legacy radius depth index candidate
        hindex hcandidateBound hseam'
      have hlegacyMem : legacy.get ⟨candidate,
          hcandidateBound.trans_eq hlens⟩ ∈ legacy := List.get_mem _ _
      have hlegacyMemLevels : legacy.get ⟨candidate,
          hcandidateBound.trans_eq hlens⟩ ∈
          TessellaProofs.triangleLevels
            (fun x => TessellaProofs.p2Children x
              TessellaProofs.inverseGoldenRatio)
            (TessellaProofs.p2WheelRoots (radius : ℝ) 0) depth := by
        rw [← legacyHalves_eq_wheel_levels]
        simpa [legacy] using hlegacyMem
      rcases hunique (legacy.get ⟨candidate,
        hcandidateBound.trans_eq hlens⟩) hlegacyMemLevels hseg with heq | heq
      · have := (legacyHalves_nodup (radius : ℝ) depth hr).getElem_inj_iff.mp
          (by simpa [legacy, tri] using heq)
        exact (hcandidateNe this).elim
      · exact (legacyHalves_nodup (radius : ℝ) depth hr).getElem_inj_iff.mp
          (by simpa [legacy] using heq)
  have hfast : TessellaExact.P2.partnerIndexFast exact
      (TessellaExact.P2.seamBuckets exact) index = some partnerIndex := by
    rw [TessellaExact.P2.partnerIndexFast_eq_spec]
    rw [TessellaExact.P2.partnerIndex, hcandidates]
  refine ⟨partnerIndex, hpartnerExact, hneIndex, ?_, hcandidates, hfast, ?_⟩
  · simpa [exact, hindex, hpartnerExact] using hkind
  by_cases horder : index < partnerIndex
  · left
    refine ⟨horder, ?_⟩
    have htile := TessellaExact.P2.mergeHalvesBy_contains_pair exact
      (TessellaExact.P2.partnerIndexFast exact (TessellaExact.P2.seamBuckets exact))
      index partnerIndex hindex hpartnerExact hfast horder
    simpa [TessellaExact.P2.generateTiles, TessellaExact.P2.mergeHalves_eq_list, exact] using htile
  · have hreverse : partnerIndex < index := by omega
    have hpairReverse : TessellaExact.P2.partnerCandidates exact partnerIndex =
        [index] := by
      apply TessellaExact.P2.list_eq_singleton_of_nodup
      · simpa [TessellaExact.P2.partnerCandidates] using
          List.Nodup.filter _ List.nodup_range
      · have hsymm : TessellaExact.P2.sameSeam
            (exact.get ⟨partnerIndex, hpartnerExact⟩)
            (exact.get ⟨index, hindex⟩) = true := by
          apply legacy_sameSeam_at_to_exact radius depth partnerIndex index
            hpartnerExact hindex
          · simpa [legacy, tri, hlens] using hordered.1.symm
          · rw [TessellaProofs.SameSeamSegment]
            exact Or.inl ⟨hordered.2.1.symm, hordered.2.2.symm⟩
        rw [TessellaExact.P2.partnerCandidates]
        apply List.mem_filter.mpr
        constructor
        · exact List.mem_range.mpr hindex
        · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
          constructor
          · exact hneIndex.symm
          · simpa [exact, hpartnerExact, hindex] using hsymm
      · intro candidate hcandidate
        simp only [TessellaExact.P2.partnerCandidates, List.mem_filter,
          List.mem_range, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcandidate
        rcases hcandidate with ⟨hcandidateBound, hcandidateNe, hseam⟩
        have hseam' : TessellaExact.P2.sameSeam
            (exact.get ⟨partnerIndex, hpartnerExact⟩)
            (exact.get ⟨candidate, hcandidateBound⟩) = true := by
          simpa [exact, hpartnerExact, hcandidateBound] using hseam
        have hseg := exact_sameSeam_at_to_legacy radius depth partnerIndex candidate
          hpartnerExact hcandidateBound hseam'
        have hseg' : TessellaProofs.SameSeamSegment tri
            (legacy.get ⟨candidate, hcandidateBound.trans_eq hlens⟩) := by
          unfold TessellaProofs.SameSeamSegment at hseg ⊢
          rcases hordered.2 with ⟨hb, hc⟩
          rcases hseg with ⟨hpb, hpc⟩ | ⟨hpc, hpb⟩
          · exact Or.inl ⟨hb.trans hpb, hc.trans hpc⟩
          · exact Or.inr ⟨hb.trans hpc, hc.trans hpb⟩
        have hlegacyMemLevels : legacy.get ⟨candidate,
          hcandidateBound.trans_eq hlens⟩ ∈ legacy := List.get_mem _ _
        have hlegacyMemLevels' : legacy.get ⟨candidate,
          hcandidateBound.trans_eq hlens⟩ ∈
          TessellaProofs.triangleLevels
            (fun x => TessellaProofs.p2Children x
              TessellaProofs.inverseGoldenRatio)
            (TessellaProofs.p2WheelRoots (radius : ℝ) 0) depth := by
          rw [← legacyHalves_eq_wheel_levels]
          simpa [legacy] using hlegacyMemLevels
        rcases hunique (legacy.get ⟨candidate,
          hcandidateBound.trans_eq hlens⟩) hlegacyMemLevels' hseg' with heq | heq
        · exact (legacyHalves_nodup (radius : ℝ) depth hr).getElem_inj_iff.mp
            (by simpa [legacy, tri] using heq)
        · have := (legacyHalves_nodup (radius : ℝ) depth hr).getElem_inj_iff.mp
            (by simpa [legacy] using heq)
          exact (hcandidateNe this).elim
    have hfastReverse : TessellaExact.P2.partnerIndexFast exact
        (TessellaExact.P2.seamBuckets exact) partnerIndex = some index := by
      rw [TessellaExact.P2.partnerIndexFast_eq_spec]
      rw [TessellaExact.P2.partnerIndex, hpairReverse]
    right
    refine ⟨hreverse, ?_⟩
    have htile := TessellaExact.P2.mergeHalvesBy_contains_pair exact
      (TessellaExact.P2.partnerIndexFast exact (TessellaExact.P2.seamBuckets exact))
      partnerIndex index hpartnerExact hindex hfastReverse hreverse
    simpa [TessellaExact.P2.generateTiles, TessellaExact.P2.mergeHalves_eq_list, exact] using htile

end TessellaComplex.ExactP2
