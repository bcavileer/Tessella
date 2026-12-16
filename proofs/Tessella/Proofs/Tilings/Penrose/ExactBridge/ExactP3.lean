module

public import Tessella.Exact.Tilings.Penrose.P3
public import Tessella.Proofs.Tilings.Penrose.ExactBridge.ExactP2
public import Tessella.Proofs.Tilings.Penrose.Substitution.P3WheelEdges

/-!
# Exact P3 correspondence and closed-disk pairing

Connects the executable `Tessella.Exact.P3` generator to the {lean}`ℂ` model through
the shifted embedding `z ↦ unit (-π/10) * Zeta10.toComplexHom z`, aligning the
exact {lit}`ζ₁₀ ^ i` rays with {lit}`Tessella.Proofs.p3WheelTriangle radius 0 i` and
`penrose.ts`. Proves exact correspondence and closed-disk seam pairing for all
36° rotation steps {lit}`k`.
-/

public section

namespace Tessella.Proofs.ExactP3

open Tessella.Exact
open Tessella.Proofs.P2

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

/-- Interpret an exact P3 half in {lean}`ℂ` via {name}`toComplexShifted`. -/
@[expose] noncomputable def toHalf (half : Tessella.Exact.P3.ExactHalf) :
    Tessella.Exact.P3.Half ℂ :=
  half.map toComplexShifted

/-- Interpret a legacy {name}`Tessella.Proofs.Triangle` as a P3 half over {lean}`ℂ`. -/
@[expose] def ofLegacyP3 (tri : Tessella.Proofs.Triangle) : Tessella.Exact.P3.Half ℂ :=
  ⟨Tessella.Exact.P3.Kind.ofBool tri.kind, ofPoint tri.a, ofPoint tri.b, ofPoint tri.c⟩

theorem toComplexShifted_lineMap (a b : Zeta10) :
    toComplexShifted (Tessella.Exact.P2.lineMap a b) =
      Tessella.Proofs.lineMap (toComplexShifted a) (toComplexShifted b) Real.goldenRatio⁻¹ := by
  rw [toComplexShifted, ExactP2.toComplex_lineMap, Tessella.Proofs.lineMap_mul]
  rfl

theorem children_correspond (half : Tessella.Exact.P3.ExactHalf) :
    (Tessella.Exact.P3.children half).map toHalf =
      Tessella.Exact.P3.Half.children
        (fun a b => Tessella.Proofs.lineMap a b Real.goldenRatio⁻¹) (toHalf half) :=
  Tessella.Exact.P3.Half.children_map toComplexShifted Tessella.Exact.P2.lineMap
    (fun a b => Tessella.Proofs.lineMap a b Real.goldenRatio⁻¹) toComplexShifted_lineMap half

theorem ofLegacyP3_children (tri : Tessella.Proofs.Triangle) (t : ℝ) :
    (Tessella.Proofs.p3Children tri t).map ofLegacyP3 =
      Tessella.Exact.P3.Half.children
        (fun a b => Tessella.Proofs.lineMap a b t) (ofLegacyP3 tri) := by
  cases tri with
  | mk kind a b c =>
    cases kind <;>
      simp [Tessella.Proofs.p3Children, Tessella.Exact.P3.Half.children, ofLegacyP3,
        Tessella.Exact.P3.Kind.ofBool]

theorem wheelHalf_correspond (radius : Int) (i : Nat) :
    toHalf (Tessella.Exact.P3.wheelHalf radius i) =
      ofLegacyP3 (Tessella.Proofs.p3WheelTriangle (radius : ℝ) 0 i) := by
  have hray (n : Nat) :
      toComplexShifted (Zeta10.scale (Zeta10.pow Zeta10.zeta n) radius) =
        ofPoint (Tessella.Proofs.wheelRay (radius : ℝ) (((2 * (n : ℝ) - 1) * Real.pi) / 10 + 0)) := by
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
        ofPoint (Tessella.Proofs.wheelRay (radius : ℝ) (((2 * (i : ℝ) + 1) * Real.pi) / 10 + 0)) := by
    have h := hray (i + 1)
    have harg : ((2 * ((i + 1 : Nat) : ℝ) - 1) * Real.pi) / 10 + 0 =
        ((2 * (i : ℝ) + 1) * Real.pi) / 10 + 0 := by push_cast; ring
    rwa [harg] at h
  have h0 : toComplexShifted Zeta10.zero = ofPoint Tessella.Proofs.wheelOrigin := by
    simp [toComplexShifted, ofPoint_wheelOrigin]
  unfold Tessella.Exact.P3.wheelHalf Tessella.Proofs.p3WheelTriangle
  dsimp only
  split <;> simp [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3,
    Tessella.Exact.P3.Kind.ofBool, hray i, hray1, h0]

/-- Every finite exact executable P3 half agrees through {name}`toHalf` with the
trigonometric P3 wheel levels at {lit}`rotation = 0`. -/
theorem generateHalves_correspond (radius : Int) (depth : Nat) :
    (Tessella.Exact.P3.generateHalves radius depth).map toHalf =
      (Tessella.Proofs.triangleLevels
        (fun tri => Tessella.Proofs.p3Children tri Tessella.Proofs.inverseGoldenRatio)
        (Tessella.Proofs.p3WheelRoots (radius : ℝ) 0) depth).map ofLegacyP3 := by
  induction depth with
  | zero =>
      simp only [Tessella.Exact.P3.generateHalves, Tessella.Exact.P3.Half.iterateSubdivide,
        Tessella.Exact.P3.initialWheel, Tessella.Proofs.triangleLevels,
        Tessella.Proofs.p3WheelRoots, List.map_map]
      congr 1
      funext i
      exact wheelHalf_correspond radius i
  | succ depth ih =>
      simp only [Tessella.Exact.P3.generateHalves, Tessella.Exact.P3.Half.iterateSubdivide,
        Tessella.Proofs.triangleLevels, List.map_flatMap]
      have hL : (Tessella.Exact.P3.generateHalves radius depth).flatMap
            (fun x => (Tessella.Exact.P3.Half.children Tessella.Exact.P2.lineMap x).map toHalf) =
          ((Tessella.Exact.P3.generateHalves radius depth).map toHalf).flatMap
            (Tessella.Exact.P3.Half.children
              (fun a b => Tessella.Proofs.lineMap a b Real.goldenRatio⁻¹)) := by
        rw [List.flatMap_map]
        congr 1; funext x
        exact children_correspond x
      have hR : (Tessella.Proofs.triangleLevels
            (fun tri => Tessella.Proofs.p3Children tri Tessella.Proofs.inverseGoldenRatio)
            (Tessella.Proofs.p3WheelRoots (radius : ℝ) 0) depth).flatMap
            (fun x => (Tessella.Proofs.p3Children x Tessella.Proofs.inverseGoldenRatio).map ofLegacyP3) =
          ((Tessella.Proofs.triangleLevels
            (fun tri => Tessella.Proofs.p3Children tri Tessella.Proofs.inverseGoldenRatio)
            (Tessella.Proofs.p3WheelRoots (radius : ℝ) 0) depth).map ofLegacyP3).flatMap
            (Tessella.Exact.P3.Half.children
              (fun a b => Tessella.Proofs.lineMap a b Real.goldenRatio⁻¹)) := by
        rw [List.flatMap_map]
        congr 1; funext x
        rw [ExactP2.inverseGoldenRatio_eq_real]
        exact ofLegacyP3_children x Real.goldenRatio⁻¹
      change (Tessella.Exact.P3.generateHalves radius depth).flatMap _ = _
      rw [hL, hR, ih]

private theorem normSq_ofPoint (p : ℂ) :
    Complex.normSq (ofPoint p) =
      Tessella.Proofs.squaredDistance p Tessella.Proofs.wheelOrigin := by
  simp [Tessella.Proofs.squaredDistance, show Tessella.Proofs.wheelOrigin = 0 from rfl]

private theorem exact_sameSeam_to_legacy
    (exactLeft exactRight : Tessella.Exact.P3.ExactHalf)
    (legacyLeft legacyRight : Tessella.Proofs.Triangle)
    (hleft : toHalf exactLeft = ofLegacyP3 legacyLeft)
    (hright : toHalf exactRight = ofLegacyP3 legacyRight)
    (hs : Tessella.Exact.P3.sameSeam exactLeft exactRight = true) :
    Tessella.Proofs.SameSeamSegment legacyLeft legacyRight := by
  simp only [Tessella.Exact.P3.sameSeam, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
  have hbl := congrArg Tessella.Exact.P3.Half.b hleft
  have hcl := congrArg Tessella.Exact.P3.Half.c hleft
  have hbr := congrArg Tessella.Exact.P3.Half.b hright
  have hcr := congrArg Tessella.Exact.P3.Half.c hright
  rcases hs with ⟨_, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩
  · left
    refine ⟨ofPoint_injective ?_, ofPoint_injective ?_⟩
    · simpa [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3] using
        hbl.symm.trans ((congrArg toComplexShifted hb).trans hbr)
    · simpa [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3] using
        hcl.symm.trans ((congrArg toComplexShifted hc).trans hcr)
  · right
    refine ⟨ofPoint_injective ?_, ofPoint_injective ?_⟩
    · simpa [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3] using
        hbl.symm.trans ((congrArg toComplexShifted hb).trans hcr)
    · simpa [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3] using
        hcl.symm.trans ((congrArg toComplexShifted hc).trans hbr)

private theorem legacy_sameSeam_to_exact
    (exactLeft exactRight : Tessella.Exact.P3.ExactHalf)
    (legacyLeft legacyRight : Tessella.Proofs.Triangle)
    (hleft : toHalf exactLeft = ofLegacyP3 legacyLeft)
    (hright : toHalf exactRight = ofLegacyP3 legacyRight)
    (hkind : legacyLeft.kind = legacyRight.kind)
    (hs : Tessella.Proofs.SameSeamSegment legacyLeft legacyRight) :
    Tessella.Exact.P3.sameSeam exactLeft exactRight = true := by
  have hbl := congrArg Tessella.Exact.P3.Half.b hleft
  have hcl := congrArg Tessella.Exact.P3.Half.c hleft
  have hbr := congrArg Tessella.Exact.P3.Half.b hright
  have hcr := congrArg Tessella.Exact.P3.Half.c hright
  have hkL : exactLeft.kind = Tessella.Exact.P3.Kind.ofBool legacyLeft.kind := by
    simpa [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3] using
      congrArg Tessella.Exact.P3.Half.kind hleft
  have hkR : exactRight.kind = Tessella.Exact.P3.Kind.ofBool legacyRight.kind := by
    simpa [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3] using
      congrArg Tessella.Exact.P3.Half.kind hright
  simp only [Tessella.Exact.P3.sameSeam, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨by rw [hkL, hkR, hkind], ?_⟩
  rcases hs with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · left
    refine ⟨toComplexShifted_injective ?_, toComplexShifted_injective ?_⟩
    · simpa [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3] using
        hbl.trans ((congrArg ofPoint hb).trans hbr.symm)
    · simpa [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3] using
        hcl.trans ((congrArg ofPoint hc).trans hcr.symm)
  · right
    refine ⟨toComplexShifted_injective ?_, toComplexShifted_injective ?_⟩
    · simpa [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3] using
        hbl.trans ((congrArg ofPoint hb).trans hcr.symm)
    · simpa [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3] using
        hcl.trans ((congrArg ofPoint hc).trans hbr.symm)

private theorem partnerCandidates_eq_singleton_of_unique
    (halves : List Tessella.Exact.P3.ExactHalf) (i j : Nat)
    (hj : j < halves.length) (hne : j ≠ i)
    (hsame : Tessella.Exact.P3.sameSeam halves[i]! halves[j]! = true)
    (huniq : ∀ c, c < halves.length → c ≠ i →
      Tessella.Exact.P3.sameSeam halves[i]! halves[c]! = true → c = j) :
    Tessella.Exact.P3.partnerCandidates halves i = [j] := by
  apply Tessella.Exact.P2.list_eq_singleton_of_nodup
  · simpa [Tessella.Exact.P3.partnerCandidates] using
      List.Nodup.filter _ List.nodup_range
  · simpa [Tessella.Exact.P3.partnerCandidates, hj, hne] using hsame
  · intro c hc
    simp only [Tessella.Exact.P3.partnerCandidates, List.mem_filter,
      List.mem_range, Bool.and_eq_true, bne_iff_ne] at hc
    exact huniq c hc.1 hc.2.1 hc.2.2

/-- For an unpruned exact finite-level P3 half with a seam endpoint in the
closed inner disk ({lit}`|z| ≤ 0.9 · |radius|`), the executable merger finds its
unique same-kind partner and emits their merged rhombus. -/
theorem generateTiles_pairs_closed_disk_half
    (radius : Int) (depth index : Nat)
    (hindex : index < (Tessella.Exact.P3.generateHalves radius depth).length)
    (hr : radius ≠ 0)
    (hinside :
      Complex.normSq (Zeta10.toComplexHom
        ((Tessella.Exact.P3.generateHalves radius depth)[index]).b) ≤
        (9 / 10 * (radius : ℝ)) ^ 2 ∨
      Complex.normSq (Zeta10.toComplexHom
        ((Tessella.Exact.P3.generateHalves radius depth)[index]).c) ≤
        (9 / 10 * (radius : ℝ)) ^ 2) :
    let exact := Tessella.Exact.P3.generateHalves radius depth
    let left := exact[index]
    ∃ partnerIndex, ∃ hpartner : partnerIndex < exact.length,
      let right := exact[partnerIndex]
      partnerIndex ≠ index ∧
      right.kind = left.kind ∧
      (∀ c, c < exact.length → c ≠ index →
        Tessella.Exact.P3.sameSeam left exact[c]! = true → c = partnerIndex) ∧
      (((index < partnerIndex) ∧
        (⟨left.kind, #[left.a, left.b, right.a, left.c]⟩ : Tessella.Exact.P3.Tile) ∈
          Tessella.Exact.P3.generateTiles radius depth) ∨
       ((partnerIndex < index) ∧
        (⟨right.kind, #[right.a, right.b, left.a, right.c]⟩ : Tessella.Exact.P3.Tile) ∈
          Tessella.Exact.P3.generateTiles radius depth)) := by
  classical
  let exact := Tessella.Exact.P3.generateHalves radius depth
  let legacy := Tessella.Proofs.triangleLevels
    (fun tri => Tessella.Proofs.p3Children tri Tessella.Proofs.inverseGoldenRatio)
    (Tessella.Proofs.p3WheelRoots (radius : ℝ) 0) depth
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
      Tessella.Proofs.squaredDistance p Tessella.Proofs.wheelOrigin ≤
        (9 / 10 * (radius : ℝ)) ^ 2 := by
    rcases hinside with hb | hc
    · refine ⟨tri.b, Or.inl rfl, ?_⟩
      have hbeq : toComplexShifted (exact[index]).b = ofPoint tri.b := by
        simpa [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3, exact, tri] using
          congrArg Tessella.Exact.P3.Half.b hcorrI
      rw [← normSq_ofPoint, ← hbeq, normSq_toComplexShifted]
      exact hb
    · refine ⟨tri.c, Or.inr rfl, ?_⟩
      have hceq : toComplexShifted (exact[index]).c = ofPoint tri.c := by
        simpa [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3, exact, tri] using
          congrArg Tessella.Exact.P3.Half.c hcorrI
      rw [← normSq_ofPoint, ← hceq, normSq_toComplexShifted]
      exact hc
  obtain ⟨p, hp, hpInside⟩ := hinsideLegacy
  obtain ⟨partner, hpartner, hne, hordered, hunique⟩ :=
    Tessella.Proofs.p3_wheel_interior_disk_has_unique_partner
      (radius : ℝ) 0 hrR depth tri p htri hp hpInside
  obtain ⟨⟨partnerIndex, hpartnerIndex⟩, rfl⟩ := List.mem_iff_get.mp hpartner
  have hpartnerExact : partnerIndex < exact.length := by simpa [hlens] using hpartnerIndex
  have hcorrP := hcorrAt partnerIndex hpartnerExact
  have hnodup : legacy.Nodup :=
    Tessella.Proofs.p3_wheel_levels_nodup (radius : ℝ) 0 hrR depth
  have hneIndex : partnerIndex ≠ index := by
    intro heq
    apply hne
    simp [legacy, tri, heq]
  have hkind : exact[partnerIndex].kind = exact[index].kind := by
    have hk := congrArg Tessella.Exact.P3.Half.kind hcorrP
    have hi := congrArg Tessella.Exact.P3.Half.kind hcorrI
    calc
      exact[partnerIndex].kind =
          Tessella.Exact.P3.Kind.ofBool legacy[partnerIndex].kind := by
            simpa [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3] using hk
      _ = Tessella.Exact.P3.Kind.ofBool tri.kind := by
            simpa [legacy] using congrArg Tessella.Exact.P3.Kind.ofBool hordered.1.symm
      _ = exact[index].kind := by
            simpa [toHalf, Tessella.Exact.P3.Half.map, ofLegacyP3, tri] using hi.symm
  have hsame : Tessella.Exact.P3.sameSeam exact[index]! exact[partnerIndex]! = true := by
    have h := legacy_sameSeam_to_exact exact[index] exact[partnerIndex]
      tri legacy[partnerIndex] hcorrI hcorrP hordered.1 (Or.inl hordered.2)
    simpa [exact, hindex, hpartnerExact] using h
  have huniqAt : ∀ c, c < exact.length → c ≠ index →
      Tessella.Exact.P3.sameSeam exact[index]! exact[c]! = true → c = partnerIndex := by
    intro c hc hcne hseam
    have hseam' : Tessella.Exact.P3.sameSeam exact[index] exact[c] = true := by
      simpa [exact, hindex, hc] using hseam
    have hseg := exact_sameSeam_to_legacy exact[index] exact[c]
      tri (legacy[c]'(hc.trans_eq hlens)) hcorrI (hcorrAt c hc) hseam'
    rcases hunique (legacy[c]'(hc.trans_eq hlens)) (List.getElem_mem _) hseg with heq | heq
    · exact (hcne (hnodup.getElem_inj_iff.mp (by simpa [tri] using heq))).elim
    · exact hnodup.getElem_inj_iff.mp (by simpa using heq)
  have hfast : Tessella.Exact.P3.partnerIndexFast exact index = some partnerIndex := by
    rw [Tessella.Exact.P3.partnerIndexFast_eq_spec, Tessella.Exact.P3.partnerIndex,
      partnerCandidates_eq_singleton_of_unique exact index partnerIndex hpartnerExact hneIndex
        hsame huniqAt]
    rfl
  refine ⟨partnerIndex, hpartnerExact, hneIndex, hkind, ?_, ?_⟩
  · intro c hc hcne hseam
    exact huniqAt c hc hcne (by simpa [exact, hindex] using hseam)
  by_cases horder : index < partnerIndex
  · left
    refine ⟨horder, ?_⟩
    have htile := Tessella.Exact.P3.mergeHalvesBy_contains_pair exact
      (Tessella.Exact.P3.partnerIndexFast exact)
      index partnerIndex hindex hpartnerExact hfast horder
    simpa [Tessella.Exact.P3.generateTiles, Tessella.Exact.P3.mergeHalves_eq_list,
      exact, hindex, hpartnerExact] using htile
  · have hreverse : partnerIndex < index := by omega
    have hsameRev : Tessella.Exact.P3.sameSeam exact[partnerIndex]! exact[index]! = true := by
      have h := legacy_sameSeam_to_exact exact[partnerIndex] exact[index]
        legacy[partnerIndex] tri hcorrP hcorrI hordered.1.symm
        (Or.inl ⟨hordered.2.1.symm, hordered.2.2.symm⟩)
      simpa [exact, hindex, hpartnerExact] using h
    have huniqRev : ∀ c, c < exact.length → c ≠ partnerIndex →
        Tessella.Exact.P3.sameSeam exact[partnerIndex]! exact[c]! = true → c = index := by
      intro c hc hcne hseam
      have hseam' : Tessella.Exact.P3.sameSeam exact[partnerIndex] exact[c] = true := by
        simpa [exact, hpartnerExact, hc] using hseam
      have hseg := exact_sameSeam_to_legacy exact[partnerIndex] exact[c]
        legacy[partnerIndex] (legacy[c]'(hc.trans_eq hlens)) hcorrP (hcorrAt c hc) hseam'
      have hseg' : Tessella.Proofs.SameSeamSegment tri (legacy[c]'(hc.trans_eq hlens)) := by
        unfold Tessella.Proofs.SameSeamSegment at hseg ⊢
        rcases hordered.2 with ⟨hb, hc'⟩
        rcases hseg with ⟨hpb, hpc⟩ | ⟨hpc, hpb⟩
        · exact Or.inl ⟨hb.trans hpb, hc'.trans hpc⟩
        · exact Or.inr ⟨hb.trans hpc, hc'.trans hpb⟩
      rcases hunique (legacy[c]'(hc.trans_eq hlens)) (List.getElem_mem _) hseg' with heq | heq
      · exact hnodup.getElem_inj_iff.mp (by simpa [tri] using heq)
      · exact (hcne (hnodup.getElem_inj_iff.mp (by simpa using heq))).elim
    have hfastRev : Tessella.Exact.P3.partnerIndexFast exact partnerIndex = some index := by
      rw [Tessella.Exact.P3.partnerIndexFast_eq_spec, Tessella.Exact.P3.partnerIndex,
        partnerCandidates_eq_singleton_of_unique exact partnerIndex index hindex hneIndex.symm
          hsameRev huniqRev]
      rfl
    right
    refine ⟨hreverse, ?_⟩
    have htile := Tessella.Exact.P3.mergeHalvesBy_contains_pair exact
      (Tessella.Exact.P3.partnerIndexFast exact)
      partnerIndex index hpartnerExact hindex hfastRev hreverse
    simpa [Tessella.Exact.P3.generateTiles, Tessella.Exact.P3.mergeHalves_eq_list,
      exact, hindex, hpartnerExact] using htile

private theorem normSq_zeta_pow (k : Nat) : Complex.normSq (ζ ^ k) = 1 := by
  have h1 : Complex.normSq ζ = 1 := by
    rw [← unit_pi_div_five, unit, ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I]
    norm_num
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Complex.normSq_mul, ih, h1, one_mul]

/-- The exact P3 closed-disk pairing theorem extends to every 36° rotation {name}`k`. -/
theorem generateTilesRotated_pairs_closed_disk_half
    (k : Nat) (radius : Int) (depth index : Nat)
    (hindex : index < (Tessella.Exact.P3.generateHalvesRotated k radius depth).length)
    (hr : radius ≠ 0)
    (hinside :
      Complex.normSq (Zeta10.toComplexHom
        ((Tessella.Exact.P3.generateHalvesRotated k radius depth)[index]).b) ≤
        (9 / 10 * (radius : ℝ)) ^ 2 ∨
      Complex.normSq (Zeta10.toComplexHom
        ((Tessella.Exact.P3.generateHalvesRotated k radius depth)[index]).c) ≤
        (9 / 10 * (radius : ℝ)) ^ 2) :
    let rot := Tessella.Exact.P3.generateHalvesRotated k radius depth
    let left := rot[index]
    ∃ partnerIndex, ∃ hpartner : partnerIndex < rot.length,
      let right := rot[partnerIndex]
      partnerIndex ≠ index ∧
      right.kind = left.kind ∧
      (((index < partnerIndex) ∧
        (⟨left.kind, #[left.a, left.b, right.a, left.c]⟩ : Tessella.Exact.P3.Tile) ∈
          Tessella.Exact.P3.mergeHalves rot) ∨
       ((partnerIndex < index) ∧
        (⟨right.kind, #[right.a, right.b, left.a, right.c]⟩ : Tessella.Exact.P3.Tile) ∈
          Tessella.Exact.P3.mergeHalves rot)) := by
  have hrotEq := Tessella.Exact.P3.generateHalvesRotated_eq_map k radius depth
  have hlen : (Tessella.Exact.P3.generateHalvesRotated k radius depth).length =
      (Tessella.Exact.P3.generateHalves radius depth).length := by
    rw [hrotEq, List.length_map]
  have hindex0 : index < (Tessella.Exact.P3.generateHalves radius depth).length :=
    hindex.trans_eq hlen
  have hget : ∀ (j : Nat) (hj : j < (Tessella.Exact.P3.generateHalvesRotated k radius depth).length),
      (Tessella.Exact.P3.generateHalvesRotated k radius depth)[j] =
        Tessella.Exact.P3.Half.rotate k
          ((Tessella.Exact.P3.generateHalves radius depth)[j]'(hj.trans_eq hlen)) := by
    intro j hj
    simp [hrotEq]
  have hinside0 :
      Complex.normSq (Zeta10.toComplexHom
        ((Tessella.Exact.P3.generateHalves radius depth)[index]'hindex0).b) ≤
        (9 / 10 * (radius : ℝ)) ^ 2 ∨
      Complex.normSq (Zeta10.toComplexHom
        ((Tessella.Exact.P3.generateHalves radius depth)[index]'hindex0).c) ≤
        (9 / 10 * (radius : ℝ)) ^ 2 := by
    rcases hinside with hb | hc
    · left
      rw [hget index hindex] at hb
      simpa [Tessella.Exact.P3.Half.rotate, Tessella.Exact.P3.Half.map,
        Complex.normSq_mul, normSq_zeta_pow] using hb
    · right
      rw [hget index hindex] at hc
      simpa [Tessella.Exact.P3.Half.rotate, Tessella.Exact.P3.Half.map,
        Complex.normSq_mul, normSq_zeta_pow] using hc
  obtain ⟨partnerIndex, hpartner0, hne, hkind, _, hmem⟩ :=
    generateTiles_pairs_closed_disk_half radius depth index hindex0 hr hinside0
  have hpartner : partnerIndex < (Tessella.Exact.P3.generateHalvesRotated k radius depth).length :=
    hpartner0.trans_eq hlen.symm
  refine ⟨partnerIndex, hpartner, hne, ?_, ?_⟩
  · rw [hget index hindex, hget partnerIndex hpartner]
    simpa [Tessella.Exact.P3.Half.rotate, Tessella.Exact.P3.Half.map] using hkind
  · rw [Tessella.Exact.P3.mergeHalves_generateHalvesRotated]
    rcases hmem with ⟨hord, htile⟩ | ⟨hord, htile⟩
    · left
      refine ⟨hord, ?_⟩
      have hmap : Tessella.Exact.P3.Tile.rotate k
          ⟨(Tessella.Exact.P3.generateHalves radius depth)[index].kind,
            #[(Tessella.Exact.P3.generateHalves radius depth)[index].a,
              (Tessella.Exact.P3.generateHalves radius depth)[index].b,
              (Tessella.Exact.P3.generateHalves radius depth)[partnerIndex].a,
              (Tessella.Exact.P3.generateHalves radius depth)[index].c]⟩ ∈
          (Tessella.Exact.P3.generateTiles radius depth).map (Tessella.Exact.P3.Tile.rotate k) :=
        Array.mem_map.mpr ⟨_, htile, rfl⟩
      rw [hget index hindex, hget partnerIndex hpartner]
      simpa [Tessella.Exact.P3.Tile.rotate, Tessella.Exact.P3.Half.rotate,
        Tessella.Exact.P3.Half.map] using hmap
    · right
      refine ⟨hord, ?_⟩
      have hmap : Tessella.Exact.P3.Tile.rotate k
          ⟨(Tessella.Exact.P3.generateHalves radius depth)[partnerIndex].kind,
            #[(Tessella.Exact.P3.generateHalves radius depth)[partnerIndex].a,
              (Tessella.Exact.P3.generateHalves radius depth)[partnerIndex].b,
              (Tessella.Exact.P3.generateHalves radius depth)[index].a,
              (Tessella.Exact.P3.generateHalves radius depth)[partnerIndex].c]⟩ ∈
          (Tessella.Exact.P3.generateTiles radius depth).map (Tessella.Exact.P3.Tile.rotate k) :=
        Array.mem_map.mpr ⟨_, htile, rfl⟩
      rw [hget index hindex, hget partnerIndex hpartner]
      simpa [Tessella.Exact.P3.Tile.rotate, Tessella.Exact.P3.Half.rotate,
        Tessella.Exact.P3.Half.map] using hmap

end Tessella.Proofs.ExactP3
