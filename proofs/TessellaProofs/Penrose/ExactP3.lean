module

public import TessellaExact.P3
public import TessellaProofs.Penrose.ExactP2
public import TessellaProofs.Penrose.P3WheelEdges

/-!
# Exact P3 correspondence and closed-disk pairing

Connects the executable `TessellaExact.P3` generator to the `ℂ` model through
the shifted embedding `z ↦ unit (-π/10) * Zeta10.toComplexHom z`, aligning the
exact `ζ₁₀ ^ i` rays with `TessellaProofs.p3WheelTriangle radius 0 i` and
`penrose.ts`. Proves exact correspondence and closed-disk seam pairing for all
36° rotation steps `k`.
-/

public section

namespace TessellaComplex.ExactP3

open TessellaExact
open TessellaComplex.P2

/-- Shifted complex embedding `z ↦ exp(-iπ/10) · toComplexHom z`. -/
@[expose] noncomputable def toComplexShifted (z : Zeta10) : ℂ :=
  unit (-(Real.pi / 10)) * Zeta10.toComplexHom z

theorem toComplexShifted_injective : Function.Injective toComplexShifted := by
  intro x y h
  have hu : unit (-(Real.pi / 10)) ≠ 0 := Complex.exp_ne_zero _
  exact Zeta10.toComplexHom_injective (mul_left_cancel₀ hu h)

theorem normSq_toComplexShifted (z : Zeta10) :
    Complex.normSq (toComplexShifted z) = Complex.normSq (Zeta10.toComplexHom z) := by
  have h1 : Complex.normSq (unit (-(Real.pi / 10))) = 1 := by
    rw [unit, ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [toComplexShifted, Complex.normSq_mul, h1, one_mul]

/-- Interpret an exact P3 half in `ℂ` via `toComplexShifted`. -/
@[expose] noncomputable def toHalf (half : TessellaExact.P3.ExactHalf) :
    TessellaExact.P3.Half ℂ :=
  half.map toComplexShifted

/-- Interpret a legacy `TessellaProofs.Triangle` as a P3 half over `ℂ`. -/
@[expose] def ofLegacyP3 (tri : TessellaProofs.Triangle) : TessellaExact.P3.Half ℂ :=
  ⟨TessellaExact.P3.Kind.ofBool tri.kind, ofPoint tri.a, ofPoint tri.b, ofPoint tri.c⟩

theorem toComplexShifted_lineMap (a b : Zeta10) :
    toComplexShifted (TessellaExact.P2.lineMap a b) =
      TessellaComplex.lineMap (toComplexShifted a) (toComplexShifted b) Real.goldenRatio⁻¹ := by
  rw [toComplexShifted, ExactP2.toComplex_lineMap, TessellaComplex.lineMap_mul]
  rfl

theorem children_correspond (half : TessellaExact.P3.ExactHalf) :
    (TessellaExact.P3.children half).map toHalf =
      TessellaExact.P3.Half.children
        (fun a b => TessellaComplex.lineMap a b Real.goldenRatio⁻¹) (toHalf half) :=
  TessellaExact.P3.Half.children_map toComplexShifted TessellaExact.P2.lineMap
    (fun a b => TessellaComplex.lineMap a b Real.goldenRatio⁻¹) toComplexShifted_lineMap half

theorem ofLegacyP3_children (tri : TessellaProofs.Triangle) (t : ℝ) :
    (TessellaProofs.p3Children tri t).map ofLegacyP3 =
      TessellaExact.P3.Half.children
        (fun a b => TessellaComplex.lineMap a b t) (ofLegacyP3 tri) := by
  cases tri with
  | mk kind a b c =>
    cases kind <;>
      simp [TessellaProofs.p3Children, TessellaExact.P3.Half.children, ofLegacyP3,
        TessellaExact.P3.Kind.ofBool, ofPoint_lerp]

theorem wheelHalf_correspond (radius : Int) (i : Nat) :
    toHalf (TessellaExact.P3.wheelHalf radius i) =
      ofLegacyP3 (TessellaProofs.p3WheelTriangle (radius : ℝ) 0 i) := by
  have hray (n : Nat) :
      toComplexShifted (Zeta10.scale (Zeta10.pow Zeta10.zeta n) radius) =
        ofPoint (TessellaProofs.wheelRay (radius : ℝ) (((2 * (n : ℝ) - 1) * Real.pi) / 10 + 0)) := by
    rw [ofPoint_wheelRay, toComplexShifted, Zeta10.toComplexHom_scale,
      Zeta10.toComplexHom_powRaw, Zeta10.toComplexHom_zeta, ray]
    have hu : unit (((2 * (n : ℝ) - 1) * Real.pi) / 10 + 0) =
        unit (-(Real.pi / 10)) * ζ ^ n := by
      have harg : ((2 * (n : ℝ) - 1) * Real.pi) / 10 + 0 =
          -(Real.pi / 10) + (n : ℝ) * (Real.pi / 5) := by ring
      rw [harg, unit_add, unit_nat_mul, unit_pi_div_five]
    rw [hu]
    push_cast; ring
  have hray1 :
      toComplexShifted (Zeta10.scale (Zeta10.pow Zeta10.zeta (i + 1)) radius) =
        ofPoint (TessellaProofs.wheelRay (radius : ℝ) (((2 * (i : ℝ) + 1) * Real.pi) / 10 + 0)) := by
    have h := hray (i + 1)
    have harg : ((2 * ((i + 1 : Nat) : ℝ) - 1) * Real.pi) / 10 + 0 =
        ((2 * (i : ℝ) + 1) * Real.pi) / 10 + 0 := by push_cast; ring
    rwa [harg] at h
  have h0 : toComplexShifted Zeta10.zero = ofPoint TessellaProofs.wheelOrigin := by
    simp [toComplexShifted, ofPoint_wheelOrigin]
  unfold TessellaExact.P3.wheelHalf TessellaProofs.p3WheelTriangle
  dsimp only
  split <;> simp [toHalf, TessellaExact.P3.Half.map, ofLegacyP3,
    TessellaExact.P3.Kind.ofBool, hray i, hray1, h0]

/-- Every finite exact executable P3 half agrees through `toHalf` with the
trigonometric P3 wheel levels at `rotation = 0`. -/
theorem generateHalves_correspond (radius : Int) (depth : Nat) :
    (TessellaExact.P3.generateHalves radius depth).map toHalf =
      (TessellaProofs.triangleLevels
        (fun tri => TessellaProofs.p3Children tri TessellaProofs.inverseGoldenRatio)
        (TessellaProofs.p3WheelRoots (radius : ℝ) 0) depth).map ofLegacyP3 := by
  induction depth with
  | zero =>
      simp only [TessellaExact.P3.generateHalves, TessellaExact.P3.Half.iterateSubdivide,
        TessellaExact.P3.initialWheel, TessellaProofs.triangleLevels,
        TessellaProofs.p3WheelRoots, List.map_map]
      congr 1
      funext i
      exact wheelHalf_correspond radius i
  | succ depth ih =>
      simp only [TessellaExact.P3.generateHalves, TessellaExact.P3.Half.iterateSubdivide,
        TessellaProofs.triangleLevels, List.map_flatMap]
      have hL : (TessellaExact.P3.generateHalves radius depth).flatMap
            (fun x => (TessellaExact.P3.Half.children TessellaExact.P2.lineMap x).map toHalf) =
          ((TessellaExact.P3.generateHalves radius depth).map toHalf).flatMap
            (TessellaExact.P3.Half.children
              (fun a b => TessellaComplex.lineMap a b Real.goldenRatio⁻¹)) := by
        rw [List.flatMap_map]
        congr 1; funext x
        exact children_correspond x
      have hR : (TessellaProofs.triangleLevels
            (fun tri => TessellaProofs.p3Children tri TessellaProofs.inverseGoldenRatio)
            (TessellaProofs.p3WheelRoots (radius : ℝ) 0) depth).flatMap
            (fun x => (TessellaProofs.p3Children x TessellaProofs.inverseGoldenRatio).map ofLegacyP3) =
          ((TessellaProofs.triangleLevels
            (fun tri => TessellaProofs.p3Children tri TessellaProofs.inverseGoldenRatio)
            (TessellaProofs.p3WheelRoots (radius : ℝ) 0) depth).map ofLegacyP3).flatMap
            (TessellaExact.P3.Half.children
              (fun a b => TessellaComplex.lineMap a b Real.goldenRatio⁻¹)) := by
        rw [List.flatMap_map]
        congr 1; funext x
        rw [ExactP2.inverseGoldenRatio_eq_real]
        exact ofLegacyP3_children x Real.goldenRatio⁻¹
      change (TessellaExact.P3.generateHalves radius depth).flatMap _ = _
      rw [hL, hR, ih]

private theorem normSq_ofPoint (p : TessellaProofs.Point) :
    Complex.normSq (ofPoint p) =
      TessellaProofs.squaredDistance p TessellaProofs.wheelOrigin := by
  simp [ofPoint, Complex.normSq_apply, TessellaProofs.squaredDistance,
    TessellaProofs.wheelOrigin]
  ring

private theorem exact_sameSeam_to_legacy
    (exactLeft exactRight : TessellaExact.P3.ExactHalf)
    (legacyLeft legacyRight : TessellaProofs.Triangle)
    (hleft : toHalf exactLeft = ofLegacyP3 legacyLeft)
    (hright : toHalf exactRight = ofLegacyP3 legacyRight)
    (hs : TessellaExact.P3.sameSeam exactLeft exactRight = true) :
    TessellaProofs.SameSeamSegment legacyLeft legacyRight := by
  simp only [TessellaExact.P3.sameSeam, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
  have hbl := congrArg TessellaExact.P3.Half.b hleft
  have hcl := congrArg TessellaExact.P3.Half.c hleft
  have hbr := congrArg TessellaExact.P3.Half.b hright
  have hcr := congrArg TessellaExact.P3.Half.c hright
  rcases hs with ⟨_, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩
  · left
    refine ⟨ofPoint_injective ?_, ofPoint_injective ?_⟩
    · simpa [toHalf, TessellaExact.P3.Half.map, ofLegacyP3] using
        hbl.symm.trans ((congrArg toComplexShifted hb).trans hbr)
    · simpa [toHalf, TessellaExact.P3.Half.map, ofLegacyP3] using
        hcl.symm.trans ((congrArg toComplexShifted hc).trans hcr)
  · right
    refine ⟨ofPoint_injective ?_, ofPoint_injective ?_⟩
    · simpa [toHalf, TessellaExact.P3.Half.map, ofLegacyP3] using
        hbl.symm.trans ((congrArg toComplexShifted hb).trans hcr)
    · simpa [toHalf, TessellaExact.P3.Half.map, ofLegacyP3] using
        hcl.symm.trans ((congrArg toComplexShifted hc).trans hbr)

private theorem legacy_sameSeam_to_exact
    (exactLeft exactRight : TessellaExact.P3.ExactHalf)
    (legacyLeft legacyRight : TessellaProofs.Triangle)
    (hleft : toHalf exactLeft = ofLegacyP3 legacyLeft)
    (hright : toHalf exactRight = ofLegacyP3 legacyRight)
    (hkind : legacyLeft.kind = legacyRight.kind)
    (hs : TessellaProofs.SameSeamSegment legacyLeft legacyRight) :
    TessellaExact.P3.sameSeam exactLeft exactRight = true := by
  have hbl := congrArg TessellaExact.P3.Half.b hleft
  have hcl := congrArg TessellaExact.P3.Half.c hleft
  have hbr := congrArg TessellaExact.P3.Half.b hright
  have hcr := congrArg TessellaExact.P3.Half.c hright
  have hkL : exactLeft.kind = TessellaExact.P3.Kind.ofBool legacyLeft.kind := by
    simpa [toHalf, TessellaExact.P3.Half.map, ofLegacyP3] using
      congrArg TessellaExact.P3.Half.kind hleft
  have hkR : exactRight.kind = TessellaExact.P3.Kind.ofBool legacyRight.kind := by
    simpa [toHalf, TessellaExact.P3.Half.map, ofLegacyP3] using
      congrArg TessellaExact.P3.Half.kind hright
  simp only [TessellaExact.P3.sameSeam, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨by rw [hkL, hkR, hkind], ?_⟩
  rcases hs with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · left
    refine ⟨toComplexShifted_injective ?_, toComplexShifted_injective ?_⟩
    · simpa [toHalf, TessellaExact.P3.Half.map, ofLegacyP3] using
        hbl.trans ((congrArg ofPoint hb).trans hbr.symm)
    · simpa [toHalf, TessellaExact.P3.Half.map, ofLegacyP3] using
        hcl.trans ((congrArg ofPoint hc).trans hcr.symm)
  · right
    refine ⟨toComplexShifted_injective ?_, toComplexShifted_injective ?_⟩
    · simpa [toHalf, TessellaExact.P3.Half.map, ofLegacyP3] using
        hbl.trans ((congrArg ofPoint hb).trans hcr.symm)
    · simpa [toHalf, TessellaExact.P3.Half.map, ofLegacyP3] using
        hcl.trans ((congrArg ofPoint hc).trans hbr.symm)

private theorem partnerCandidates_eq_singleton_of_unique
    (halves : List TessellaExact.P3.ExactHalf) (i j : Nat)
    (hj : j < halves.length) (hne : j ≠ i)
    (hsame : TessellaExact.P3.sameSeam halves[i]! halves[j]! = true)
    (huniq : ∀ c, c < halves.length → c ≠ i →
      TessellaExact.P3.sameSeam halves[i]! halves[c]! = true → c = j) :
    TessellaExact.P3.partnerCandidates halves i = [j] := by
  apply TessellaExact.P2.list_eq_singleton_of_nodup
  · simpa [TessellaExact.P3.partnerCandidates] using
      List.Nodup.filter _ List.nodup_range
  · simpa [TessellaExact.P3.partnerCandidates, hj, hne] using hsame
  · intro c hc
    simp only [TessellaExact.P3.partnerCandidates, List.mem_filter,
      List.mem_range, Bool.and_eq_true, bne_iff_ne] at hc
    exact huniq c hc.1 hc.2.1 hc.2.2

/-- For an unpruned exact finite-level P3 half with a seam endpoint in the
closed inner disk (`|z| ≤ 0.9 · |radius|`), the executable merger finds its
unique same-kind partner and emits their merged rhombus. -/
theorem generateTiles_pairs_closed_disk_half
    (radius : Int) (depth index : Nat)
    (hindex : index < (TessellaExact.P3.generateHalves radius depth).length)
    (hr : radius ≠ 0)
    (hinside :
      Complex.normSq (Zeta10.toComplexHom
        ((TessellaExact.P3.generateHalves radius depth)[index]).b) ≤
        (9 / 10 * (radius : ℝ)) ^ 2 ∨
      Complex.normSq (Zeta10.toComplexHom
        ((TessellaExact.P3.generateHalves radius depth)[index]).c) ≤
        (9 / 10 * (radius : ℝ)) ^ 2) :
    let exact := TessellaExact.P3.generateHalves radius depth
    let left := exact[index]
    ∃ partnerIndex, ∃ hpartner : partnerIndex < exact.length,
      let right := exact[partnerIndex]
      partnerIndex ≠ index ∧
      right.kind = left.kind ∧
      (∀ c, c < exact.length → c ≠ index →
        TessellaExact.P3.sameSeam left exact[c]! = true → c = partnerIndex) ∧
      (((index < partnerIndex) ∧
        (⟨left.kind, #[left.a, left.b, right.a, left.c]⟩ : TessellaExact.P3.Tile) ∈
          TessellaExact.P3.generateTiles radius depth) ∨
       ((partnerIndex < index) ∧
        (⟨right.kind, #[right.a, right.b, left.a, right.c]⟩ : TessellaExact.P3.Tile) ∈
          TessellaExact.P3.generateTiles radius depth)) := by
  classical
  let exact := TessellaExact.P3.generateHalves radius depth
  let legacy := TessellaProofs.triangleLevels
    (fun tri => TessellaProofs.p3Children tri TessellaProofs.inverseGoldenRatio)
    (TessellaProofs.p3WheelRoots (radius : ℝ) 0) depth
  have hrR : (radius : ℝ) ≠ 0 := by exact_mod_cast hr
  have hcorr := generateHalves_correspond radius depth
  have hlens : exact.length = legacy.length := by
    have := congrArg List.length hcorr
    simpa [exact, legacy] using this
  have hcorrAt : ∀ (j : Nat) (hj : j < exact.length),
      toHalf exact[j] = ofLegacyP3 (legacy[j]'(hj.trans_eq hlens)) := by
    intro j hj
    have hget := (List.ext_get_iff.mp hcorr).2 j (by simpa [exact] using hj)
      (by simpa [legacy, hlens] using hj)
    simpa [exact, legacy, List.getElem_map] using hget
  have hlegacy : index < legacy.length := hindex.trans_eq hlens
  let tri := legacy[index]
  have htri : tri ∈ legacy := List.getElem_mem hlegacy
  have hcorrI := hcorrAt index hindex
  have hinsideLegacy : ∃ p, (p = tri.b ∨ p = tri.c) ∧
      TessellaProofs.squaredDistance p TessellaProofs.wheelOrigin ≤
        (9 / 10 * (radius : ℝ)) ^ 2 := by
    rcases hinside with hb | hc
    · refine ⟨tri.b, Or.inl rfl, ?_⟩
      have hbeq : toComplexShifted (exact[index]).b = ofPoint tri.b := by
        simpa [toHalf, TessellaExact.P3.Half.map, ofLegacyP3, exact, tri] using
          congrArg TessellaExact.P3.Half.b hcorrI
      rw [← normSq_ofPoint, ← hbeq, normSq_toComplexShifted]
      exact hb
    · refine ⟨tri.c, Or.inr rfl, ?_⟩
      have hceq : toComplexShifted (exact[index]).c = ofPoint tri.c := by
        simpa [toHalf, TessellaExact.P3.Half.map, ofLegacyP3, exact, tri] using
          congrArg TessellaExact.P3.Half.c hcorrI
      rw [← normSq_ofPoint, ← hceq, normSq_toComplexShifted]
      exact hc
  obtain ⟨p, hp, hpInside⟩ := hinsideLegacy
  obtain ⟨partner, hpartner, hne, hordered, hunique⟩ :=
    TessellaProofs.p3_wheel_interior_disk_has_unique_partner
      (radius : ℝ) 0 hrR depth tri p htri hp hpInside
  obtain ⟨⟨partnerIndex, hpartnerIndex⟩, rfl⟩ := List.mem_iff_get.mp hpartner
  have hpartnerExact : partnerIndex < exact.length := by simpa [hlens] using hpartnerIndex
  have hcorrP := hcorrAt partnerIndex hpartnerExact
  have hnodup : legacy.Nodup :=
    TessellaProofs.p3_wheel_levels_nodup (radius : ℝ) 0 hrR depth
  have hneIndex : partnerIndex ≠ index := by
    intro heq
    apply hne
    simp [legacy, tri, heq]
  have hkind : exact[partnerIndex].kind = exact[index].kind := by
    have hk := congrArg TessellaExact.P3.Half.kind hcorrP
    have hi := congrArg TessellaExact.P3.Half.kind hcorrI
    calc
      exact[partnerIndex].kind =
          TessellaExact.P3.Kind.ofBool legacy[partnerIndex].kind := by
            simpa [toHalf, TessellaExact.P3.Half.map, ofLegacyP3] using hk
      _ = TessellaExact.P3.Kind.ofBool tri.kind := by
            simpa [legacy] using congrArg TessellaExact.P3.Kind.ofBool hordered.1.symm
      _ = exact[index].kind := by
            simpa [toHalf, TessellaExact.P3.Half.map, ofLegacyP3, tri] using hi.symm
  have hsame : TessellaExact.P3.sameSeam exact[index]! exact[partnerIndex]! = true := by
    have h := legacy_sameSeam_to_exact exact[index] exact[partnerIndex]
      tri legacy[partnerIndex] hcorrI hcorrP hordered.1 (Or.inl hordered.2)
    simpa [exact, hindex, hpartnerExact] using h
  have huniqAt : ∀ c, c < exact.length → c ≠ index →
      TessellaExact.P3.sameSeam exact[index]! exact[c]! = true → c = partnerIndex := by
    intro c hc hcne hseam
    have hseam' : TessellaExact.P3.sameSeam exact[index] exact[c] = true := by
      simpa [exact, hindex, hc] using hseam
    have hseg := exact_sameSeam_to_legacy exact[index] exact[c]
      tri (legacy[c]'(hc.trans_eq hlens)) hcorrI (hcorrAt c hc) hseam'
    rcases hunique (legacy[c]'(hc.trans_eq hlens)) (List.getElem_mem _) hseg with heq | heq
    · exact (hcne (hnodup.getElem_inj_iff.mp (by simpa [tri] using heq))).elim
    · exact hnodup.getElem_inj_iff.mp (by simpa using heq)
  have hfast : TessellaExact.P3.partnerIndexFast exact index = some partnerIndex := by
    rw [TessellaExact.P3.partnerIndexFast_eq_spec, TessellaExact.P3.partnerIndex,
      partnerCandidates_eq_singleton_of_unique exact index partnerIndex hpartnerExact hneIndex
        hsame huniqAt]
    rfl
  refine ⟨partnerIndex, hpartnerExact, hneIndex, hkind, ?_, ?_⟩
  · intro c hc hcne hseam
    exact huniqAt c hc hcne (by simpa [exact, hindex] using hseam)
  by_cases horder : index < partnerIndex
  · left
    refine ⟨horder, ?_⟩
    have htile := TessellaExact.P3.mergeHalvesBy_contains_pair exact
      (TessellaExact.P3.partnerIndexFast exact)
      index partnerIndex hindex hpartnerExact hfast horder
    simpa [TessellaExact.P3.generateTiles, TessellaExact.P3.mergeHalves_eq_list,
      exact, hindex, hpartnerExact] using htile
  · have hreverse : partnerIndex < index := by omega
    have hsameRev : TessellaExact.P3.sameSeam exact[partnerIndex]! exact[index]! = true := by
      have h := legacy_sameSeam_to_exact exact[partnerIndex] exact[index]
        legacy[partnerIndex] tri hcorrP hcorrI hordered.1.symm
        (Or.inl ⟨hordered.2.1.symm, hordered.2.2.symm⟩)
      simpa [exact, hindex, hpartnerExact] using h
    have huniqRev : ∀ c, c < exact.length → c ≠ partnerIndex →
        TessellaExact.P3.sameSeam exact[partnerIndex]! exact[c]! = true → c = index := by
      intro c hc hcne hseam
      have hseam' : TessellaExact.P3.sameSeam exact[partnerIndex] exact[c] = true := by
        simpa [exact, hpartnerExact, hc] using hseam
      have hseg := exact_sameSeam_to_legacy exact[partnerIndex] exact[c]
        legacy[partnerIndex] (legacy[c]'(hc.trans_eq hlens)) hcorrP (hcorrAt c hc) hseam'
      have hseg' : TessellaProofs.SameSeamSegment tri (legacy[c]'(hc.trans_eq hlens)) := by
        unfold TessellaProofs.SameSeamSegment at hseg ⊢
        rcases hordered.2 with ⟨hb, hc'⟩
        rcases hseg with ⟨hpb, hpc⟩ | ⟨hpc, hpb⟩
        · exact Or.inl ⟨hb.trans hpb, hc'.trans hpc⟩
        · exact Or.inr ⟨hb.trans hpc, hc'.trans hpb⟩
      rcases hunique (legacy[c]'(hc.trans_eq hlens)) (List.getElem_mem _) hseg' with heq | heq
      · exact hnodup.getElem_inj_iff.mp (by simpa [tri] using heq)
      · exact (hcne (hnodup.getElem_inj_iff.mp (by simpa using heq))).elim
    have hfastRev : TessellaExact.P3.partnerIndexFast exact partnerIndex = some index := by
      rw [TessellaExact.P3.partnerIndexFast_eq_spec, TessellaExact.P3.partnerIndex,
        partnerCandidates_eq_singleton_of_unique exact partnerIndex index hindex hneIndex.symm
          hsameRev huniqRev]
      rfl
    right
    refine ⟨hreverse, ?_⟩
    have htile := TessellaExact.P3.mergeHalvesBy_contains_pair exact
      (TessellaExact.P3.partnerIndexFast exact)
      partnerIndex index hpartnerExact hindex hfastRev hreverse
    simpa [TessellaExact.P3.generateTiles, TessellaExact.P3.mergeHalves_eq_list,
      exact, hindex, hpartnerExact] using htile

private theorem normSq_zeta_pow (k : Nat) : Complex.normSq (ζ ^ k) = 1 := by
  have h1 : Complex.normSq ζ = 1 := by
    rw [← unit_pi_div_five, unit, ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I]
    norm_num
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Complex.normSq_mul, ih, h1, one_mul]

/-- The exact P3 closed-disk pairing theorem extends to every 36° rotation `k`. -/
theorem generateTilesRotated_pairs_closed_disk_half
    (k : Nat) (radius : Int) (depth index : Nat)
    (hindex : index < (TessellaExact.P3.generateHalvesRotated k radius depth).length)
    (hr : radius ≠ 0)
    (hinside :
      Complex.normSq (Zeta10.toComplexHom
        ((TessellaExact.P3.generateHalvesRotated k radius depth)[index]).b) ≤
        (9 / 10 * (radius : ℝ)) ^ 2 ∨
      Complex.normSq (Zeta10.toComplexHom
        ((TessellaExact.P3.generateHalvesRotated k radius depth)[index]).c) ≤
        (9 / 10 * (radius : ℝ)) ^ 2) :
    let rot := TessellaExact.P3.generateHalvesRotated k radius depth
    let left := rot[index]
    ∃ partnerIndex, ∃ hpartner : partnerIndex < rot.length,
      let right := rot[partnerIndex]
      partnerIndex ≠ index ∧
      right.kind = left.kind ∧
      (((index < partnerIndex) ∧
        (⟨left.kind, #[left.a, left.b, right.a, left.c]⟩ : TessellaExact.P3.Tile) ∈
          TessellaExact.P3.mergeHalves rot) ∨
       ((partnerIndex < index) ∧
        (⟨right.kind, #[right.a, right.b, left.a, right.c]⟩ : TessellaExact.P3.Tile) ∈
          TessellaExact.P3.mergeHalves rot)) := by
  have hrotEq := TessellaExact.P3.generateHalvesRotated_eq_map k radius depth
  have hlen : (TessellaExact.P3.generateHalvesRotated k radius depth).length =
      (TessellaExact.P3.generateHalves radius depth).length := by
    rw [hrotEq, List.length_map]
  have hindex0 : index < (TessellaExact.P3.generateHalves radius depth).length :=
    hindex.trans_eq hlen
  have hget : ∀ (j : Nat) (hj : j < (TessellaExact.P3.generateHalvesRotated k radius depth).length),
      (TessellaExact.P3.generateHalvesRotated k radius depth)[j] =
        TessellaExact.P3.Half.rotate k
          ((TessellaExact.P3.generateHalves radius depth)[j]'(hj.trans_eq hlen)) := by
    intro j hj
    simp [hrotEq]
  have hinside0 :
      Complex.normSq (Zeta10.toComplexHom
        ((TessellaExact.P3.generateHalves radius depth)[index]'hindex0).b) ≤
        (9 / 10 * (radius : ℝ)) ^ 2 ∨
      Complex.normSq (Zeta10.toComplexHom
        ((TessellaExact.P3.generateHalves radius depth)[index]'hindex0).c) ≤
        (9 / 10 * (radius : ℝ)) ^ 2 := by
    rcases hinside with hb | hc
    · left
      rw [hget index hindex] at hb
      simpa [TessellaExact.P3.Half.rotate, TessellaExact.P3.Half.map,
        Complex.normSq_mul, normSq_zeta_pow] using hb
    · right
      rw [hget index hindex] at hc
      simpa [TessellaExact.P3.Half.rotate, TessellaExact.P3.Half.map,
        Complex.normSq_mul, normSq_zeta_pow] using hc
  obtain ⟨partnerIndex, hpartner0, hne, hkind, _, hmem⟩ :=
    generateTiles_pairs_closed_disk_half radius depth index hindex0 hr hinside0
  have hpartner : partnerIndex < (TessellaExact.P3.generateHalvesRotated k radius depth).length :=
    hpartner0.trans_eq hlen.symm
  refine ⟨partnerIndex, hpartner, hne, ?_, ?_⟩
  · rw [hget index hindex, hget partnerIndex hpartner]
    simpa [TessellaExact.P3.Half.rotate, TessellaExact.P3.Half.map] using hkind
  · rw [TessellaExact.P3.mergeHalves_generateHalvesRotated]
    rcases hmem with ⟨hord, htile⟩ | ⟨hord, htile⟩
    · left
      refine ⟨hord, ?_⟩
      have hmap : TessellaExact.P3.Tile.rotate k
          ⟨(TessellaExact.P3.generateHalves radius depth)[index].kind,
            #[(TessellaExact.P3.generateHalves radius depth)[index].a,
              (TessellaExact.P3.generateHalves radius depth)[index].b,
              (TessellaExact.P3.generateHalves radius depth)[partnerIndex].a,
              (TessellaExact.P3.generateHalves radius depth)[index].c]⟩ ∈
          (TessellaExact.P3.generateTiles radius depth).map (TessellaExact.P3.Tile.rotate k) :=
        Array.mem_map.mpr ⟨_, htile, rfl⟩
      rw [hget index hindex, hget partnerIndex hpartner]
      simpa [TessellaExact.P3.Tile.rotate, TessellaExact.P3.Half.rotate,
        TessellaExact.P3.Half.map] using hmap
    · right
      refine ⟨hord, ?_⟩
      have hmap : TessellaExact.P3.Tile.rotate k
          ⟨(TessellaExact.P3.generateHalves radius depth)[partnerIndex].kind,
            #[(TessellaExact.P3.generateHalves radius depth)[partnerIndex].a,
              (TessellaExact.P3.generateHalves radius depth)[partnerIndex].b,
              (TessellaExact.P3.generateHalves radius depth)[index].a,
              (TessellaExact.P3.generateHalves radius depth)[partnerIndex].c]⟩ ∈
          (TessellaExact.P3.generateTiles radius depth).map (TessellaExact.P3.Tile.rotate k) :=
        Array.mem_map.mpr ⟨_, htile, rfl⟩
      rw [hget index hindex, hget partnerIndex hpartner]
      simpa [TessellaExact.P3.Tile.rotate, TessellaExact.P3.Half.rotate,
        TessellaExact.P3.Half.map] using hmap

end TessellaComplex.ExactP3
