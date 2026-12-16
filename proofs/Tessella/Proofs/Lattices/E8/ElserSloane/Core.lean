module

public import Tessella.Exact.Lattices.E8.ElserSloane
public import Tessella.Proofs.Lattices.E8.IcosianUnits
public import Tessella.Proofs.Tilings.Penrose.CutAndProject.Window

/-!
# The real 4D acceptance window

This module connects exact icosian acceptance to strict half-space
inequalities. It does not by itself prove Delone or aperiodicity properties.
-/

public section

namespace Tessella.Exact.ElserSloane

open Matrix

theorem isPositive_iff (x : ZPhi) : isPositive x = true ↔ 0 < ZPhi.toReal x := by
  rw [isPositive, PenroseWindow.isPos_iff]
  simp only [twiceAsQuadratic, QuadraticInt.toReal, ZPhi.toReal, ZPhi.golden]
  push_cast
  constructor <;> intro h <;> linarith

/-- Internal coordinates in the normalized, unweighted icosian convention. -/
@[expose] noncomputable def internalPoint (x : Icosian) : Fin 4 → ℝ :=
  let q := Icosian.numerator x
  ![ZPhi.toConjugateReal q.c0 / 2, ZPhi.toConjugateReal q.c1 / 2,
    ZPhi.toConjugateReal q.c2 / 2, ZPhi.toConjugateReal q.c3 / 2]

/-- A Galois-conjugated unit normal in normalized internal coordinates. -/
@[expose] noncomputable def internalNormal (normal : Phi4) : Fin 4 → ℝ :=
  ![ZPhi.toConjugateReal normal.c0 / 2, ZPhi.toConjugateReal normal.c1 / 2,
    ZPhi.toConjugateReal normal.c2 / 2, ZPhi.toConjugateReal normal.c3 / 2]

@[expose] noncomputable def window (radius : ℝ) : Set (Fin 4 → ℝ) :=
  {p | ∀ normal ∈ Icosian.unitNumerators, p ⬝ᵥ internalNormal normal < radius}

theorem margin_eq (radius : ZPhi) (x : Icosian) (normal : Phi4) :
    ZPhi.toReal (margin radius x normal) / 4 =
      ZPhi.toReal radius - internalPoint x ⬝ᵥ internalNormal normal := by
  simp only [margin, ZPhi.toReal_sub, ZPhi.toReal_mul, ZPhi.toReal_ofInt,
    Phi4.dot, galois, ZPhi.toReal_add', ZPhi.toReal_mul']
  norm_num [internalPoint, internalNormal, dotProduct, Fin.sum_univ_succ]
  simp only [ZPhi.toConjugateReal, ZPhi.toReal_conj]
  ring

theorem accepted_iff (radius : ZPhi) (x : Icosian) :
    accepted radius x = true ↔ internalPoint x ∈ window (ZPhi.toReal radius) := by
  simp only [accepted, List.all_eq_true, isPositive_iff, window, Set.mem_ofPred_eq]
  constructor
  · intro h normal hn
    have hm := margin_eq radius x normal
    have hp := h normal hn
    linarith
  · intro h normal hn
    have hm := margin_eq radius x normal
    have hp := h normal hn
    linarith

theorem toConjugateReal_neg (x : ZPhi) :
    ZPhi.toConjugateReal (-x) = -ZPhi.toConjugateReal x := by
  change ZPhi.toConjugateReal (ZPhi.neg x) = -ZPhi.toConjugateReal x
  cases x
  simp only [ZPhi.toConjugateReal, ZPhi.toReal_conj, ZPhi.neg, Int.cast_neg]
  ring

theorem toConjugateReal_sub (x y : ZPhi) :
    ZPhi.toConjugateReal (x - y) = ZPhi.toConjugateReal x - ZPhi.toConjugateReal y :=
  ZPhi.toConjugateReal_sub x y

theorem toConjugateReal_phi : ZPhi.toConjugateReal ZPhi.phi = 1 - ZPhi.golden := by
  simp [ZPhi.toConjugateReal, ZPhi.toReal_conj, ZPhi.phi]

theorem toConjugateReal_one : ZPhi.toConjugateReal ZPhi.one = 1 := by
  simp [ZPhi.toConjugateReal, ZPhi.toReal_conj, ZPhi.one]

theorem toConjugateReal_ofInt (n : Int) :
    ZPhi.toConjugateReal (ZPhi.ofInt n) = n := by
  simp [ZPhi.toConjugateReal, ZPhi.toReal_conj, ZPhi.ofInt]

theorem toConjugateReal_zero : ZPhi.toConjugateReal (0 : ZPhi) = 0 := by
  change ZPhi.toConjugateReal ZPhi.zero = 0
  simp [ZPhi.toConjugateReal, ZPhi.toReal_conj, ZPhi.zero]

/-- The Galois-conjugate quaternion, in the same normalization as {name}`internalPoint`. -/
@[expose] noncomputable def internalQuaternion (x : Icosian) : Quaternion ℝ :=
  let q := Icosian.numerator x
  ⟨ZPhi.toConjugateReal q.c0 / 2, ZPhi.toConjugateReal q.c1 / 2,
    ZPhi.toConjugateReal q.c2 / 2, ZPhi.toConjugateReal q.c3 / 2⟩

theorem internalQuaternion_mul (x y : Icosian) :
    internalQuaternion (Icosian.mul x y) = internalQuaternion x * internalQuaternion y := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  rcases y with ⟨⟨e, f, g, h⟩⟩
  apply Quaternion.ext
  all_goals simp only [internalQuaternion, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Icosian.numerator, Icosian.mul,
    ZPhi.toConjugateReal_add', toConjugateReal_sub, ZPhi.toConjugateReal_mul',
    toConjugateReal_phi, toConjugateReal_one, toConjugateReal_ofInt, Int.cast_ofNat]
  all_goals ring_nf
  all_goals simp only [ZPhi.golden_sq]
  all_goals ring

theorem internalQuaternion_conjugate (x : Icosian) :
    internalQuaternion (Icosian.conjugate x) = star (internalQuaternion x) := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  apply Quaternion.ext
  all_goals simp only [internalQuaternion, Icosian.numerator, Icosian.conjugate,
    ZPhi.toConjugateReal_add', toConjugateReal_sub, ZPhi.toConjugateReal_mul',
    toConjugateReal_neg, toConjugateReal_phi, toConjugateReal_one, toConjugateReal_ofInt,
    Int.cast_ofNat, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  all_goals ring

@[expose] noncomputable def quaternionVector (q : Quaternion ℝ) : Fin 4 → ℝ :=
  ![q.re, q.imI, q.imJ, q.imK]

theorem internalPoint_eq_quaternionVector (x : Icosian) :
    internalPoint x = quaternionVector (internalQuaternion x) := rfl

theorem internalNormal_eq_quaternionVector (x : Icosian) :
    internalNormal (Icosian.numerator x) = quaternionVector (internalQuaternion x) := rfl

private theorem dot_mul_left (a b c : Quaternion ℝ) :
    quaternionVector (a * b) ⬝ᵥ quaternionVector c =
      quaternionVector b ⬝ᵥ quaternionVector (star a * c) := by
  simp only [quaternionVector, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

private theorem dot_mul_right (a b c : Quaternion ℝ) :
    quaternionVector (a * b) ⬝ᵥ quaternionVector c =
      quaternionVector a ⬝ᵥ quaternionVector (c * star b) := by
  simp only [quaternionVector, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

private theorem dot_star (a b : Quaternion ℝ) :
    quaternionVector (star a) ⬝ᵥ quaternionVector b =
      quaternionVector a ⬝ᵥ quaternionVector (star b) := by
  simp only [quaternionVector, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

theorem window_mul_left (radius : ℝ) (u x : Icosian) (hu : u ∈ Icosian.units)
    (hx : internalPoint x ∈ window radius) :
    internalPoint (Icosian.mul u x) ∈ window radius := by
  intro normal hn
  rw [← Icosian.unit_decoding] at hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
  have hw := hx (Icosian.numerator (Icosian.mul (Icosian.conjugate u) v))
    (by
      rw [← Icosian.unit_decoding]
      exact List.mem_map.mpr ⟨_, Icosian.units_closed _ (Icosian.units_inverse u hu).1 _ hv, rfl⟩)
  rw [internalNormal_eq_quaternionVector, internalQuaternion_mul, internalQuaternion_conjugate,
    internalPoint_eq_quaternionVector] at hw
  rw [internalPoint_eq_quaternionVector, internalQuaternion_mul,
    internalNormal_eq_quaternionVector, dot_mul_left]
  exact hw

theorem window_mul_right (radius : ℝ) (x u : Icosian) (hu : u ∈ Icosian.units)
    (hx : internalPoint x ∈ window radius) :
    internalPoint (Icosian.mul x u) ∈ window radius := by
  intro normal hn
  rw [← Icosian.unit_decoding] at hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
  have hw := hx (Icosian.numerator (Icosian.mul v (Icosian.conjugate u)))
    (by
      rw [← Icosian.unit_decoding]
      exact List.mem_map.mpr ⟨_, Icosian.units_closed _ hv _ (Icosian.units_inverse u hu).1, rfl⟩)
  rw [internalNormal_eq_quaternionVector, internalQuaternion_mul, internalQuaternion_conjugate,
    internalPoint_eq_quaternionVector] at hw
  rw [internalPoint_eq_quaternionVector, internalQuaternion_mul,
    internalNormal_eq_quaternionVector, dot_mul_right]
  exact hw

theorem window_conjugate (radius : ℝ) (x : Icosian)
    (hx : internalPoint x ∈ window radius) :
    internalPoint (Icosian.conjugate x) ∈ window radius := by
  intro normal hn
  rw [← Icosian.unit_decoding] at hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
  have hw := hx (Icosian.numerator (Icosian.conjugate v))
    (by
      rw [← Icosian.unit_decoding]
      exact List.mem_map.mpr ⟨_, (Icosian.units_inverse v hv).1, rfl⟩)
  rw [internalNormal_eq_quaternionVector, internalQuaternion_conjugate,
    internalPoint_eq_quaternionVector] at hw
  rw [internalPoint_eq_quaternionVector, internalQuaternion_conjugate,
    internalNormal_eq_quaternionVector, dot_star]
  exact hw

theorem accepted_mul_left (radius : ZPhi) (u x : Icosian) (hu : u ∈ Icosian.units)
    (hx : accepted radius x = true) : accepted radius (Icosian.mul u x) = true :=
  (accepted_iff _ _).mpr (window_mul_left _ _ _ hu ((accepted_iff _ _).mp hx))

theorem accepted_mul_right (radius : ZPhi) (x u : Icosian) (hu : u ∈ Icosian.units)
    (hx : accepted radius x = true) : accepted radius (Icosian.mul x u) = true :=
  (accepted_iff _ _).mpr (window_mul_right _ _ _ hu ((accepted_iff _ _).mp hx))

theorem accepted_conjugate (radius : ZPhi) (x : Icosian) (hx : accepted radius x = true) :
    accepted radius (Icosian.conjugate x) = true :=
  (accepted_iff _ _).mpr (window_conjugate _ _ ((accepted_iff _ _).mp hx))

theorem internalNormal_neg (normal : Phi4) :
    internalNormal (Phi4.neg normal) = -internalNormal normal := by
  ext i
  fin_cases i <;>
    norm_num [internalNormal, Phi4.neg, toConjugateReal_neg] <;> ring

theorem window_neg (radius : ℝ) (p : Fin 4 → ℝ) (hp : p ∈ window radius) :
    -p ∈ window radius := by
  intro normal hn
  have h := hp (Phi4.neg normal) (normal_neg_closed normal hn)
  rw [internalNormal_neg, dotProduct_neg] at h
  simpa only [neg_dotProduct] using h

theorem window_zero (radius : ℝ) (hr : 0 < radius) : 0 ∈ window radius := by
  intro normal _
  simpa only [zero_dotProduct] using hr

theorem window_coord_bounds (radius : ℝ) (p : Fin 4 → ℝ) (hp : p ∈ window radius)
    (i : Fin 4) : -radius < p i ∧ p i < radius := by
  let axes : Fin 4 → Phi4 := ![
    ⟨ZPhi.ofInt 2, 0, 0, 0⟩, ⟨0, ZPhi.ofInt 2, 0, 0⟩,
    ⟨0, 0, ZPhi.ofInt 2, 0⟩, ⟨0, 0, 0, ZPhi.ofInt 2⟩]
  have hn (j : Fin 4) : axes j ∈ Icosian.unitNumerators := by
    fin_cases j <;> decide +kernel
  have h := hp (axes i) (hn i)
  have hneg := window_neg radius p hp
  have h' := hneg (axes i) (hn i)
  fin_cases i <;>
    norm_num [axes, internalNormal, toConjugateReal_ofInt, toConjugateReal_zero,
      dotProduct, Fin.sum_univ_succ] at h h' ⊢ <;>
    constructor <;> linarith

theorem window_scale (radius t : ℝ) (p : Fin 4 → ℝ) (hr : 0 < radius)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : p ∈ window radius) :
    t • p ∈ window radius := by
  intro normal hn
  rw [smul_dotProduct]
  change t * (p ⬝ᵥ internalNormal normal) < radius
  have h := hp normal hn
  by_cases hv : 0 ≤ p ⬝ᵥ internalNormal normal
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hv]
  · have hm := mul_nonpos_of_nonneg_of_nonpos ht0 (le_of_not_ge hv)
    linarith

theorem internalPoint_scale_phi (x : Icosian) :
    internalPoint (Icosian.scale ZPhi.phi x) =
      (1 - ZPhi.golden) • internalPoint x := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  ext i
  fin_cases i <;>
    simp only [internalPoint, Icosian.numerator, Icosian.scale, Phi4.scale,
      ZPhi.toConjugateReal_add', ZPhi.toConjugateReal_mul', toConjugateReal_sub,
      toConjugateReal_phi, toConjugateReal_one, toConjugateReal_ofInt] <;>
    norm_num <;> ring

/-- Golden-ratio scaling contracts the internal point into the same open window. -/
theorem accepted_phi (radius : ZPhi) (x : Icosian)
    (hr : 0 < ZPhi.toReal radius) (hx : accepted radius x = true) :
    accepted radius (Icosian.scale ZPhi.phi x) = true := by
  apply (accepted_iff _ _).mpr
  rw [internalPoint_scale_phi]
  have hg : 1 < ZPhi.golden ∧ ZPhi.golden < 2 := by
    have hs : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hp : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg _
    unfold ZPhi.golden
    constructor <;> nlinarith
  have hp := window_neg _ _ ((accepted_iff radius x).mp hx)
  have hscale := window_scale (ZPhi.toReal radius) (ZPhi.golden - 1)
    (-internalPoint x) hr (by linarith) (by linarith) hp
  have heq : (ZPhi.golden - 1) • (-internalPoint x) =
      (1 - ZPhi.golden) • internalPoint x := by
    ext i
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rwa [heq] at hscale

/-- The projected accepted icosians; no Delone or aperiodicity claim is made here. -/
@[expose] noncomputable def pointSet (radius : ZPhi) : Set (Quaternion ℝ) :=
  {p | ∃ x : Icosian, accepted radius x = true ∧ Icosian.toQuaternion x = p}

theorem pointSet_mul_left (radius : ZPhi) (u : Icosian) (hu : u ∈ Icosian.units)
    {p : Quaternion ℝ} (hp : p ∈ pointSet radius) :
    Icosian.toQuaternion u * p ∈ pointSet radius := by
  obtain ⟨x, hx, rfl⟩ := hp
  exact ⟨Icosian.mul u x, accepted_mul_left radius u x hu hx, Icosian.toQuaternion_mul u x⟩

theorem pointSet_mul_right (radius : ZPhi) (u : Icosian) (hu : u ∈ Icosian.units)
    {p : Quaternion ℝ} (hp : p ∈ pointSet radius) :
    p * Icosian.toQuaternion u ∈ pointSet radius := by
  obtain ⟨x, hx, rfl⟩ := hp
  exact ⟨Icosian.mul x u, accepted_mul_right radius x u hu hx, Icosian.toQuaternion_mul x u⟩

theorem pointSet_inflation (radius : ZPhi) (hr : 0 < ZPhi.toReal radius)
    {p : Quaternion ℝ} (hp : p ∈ pointSet radius) :
    ZPhi.golden • p ∈ pointSet radius := by
  obtain ⟨x, hx, rfl⟩ := hp
  refine ⟨Icosian.scale ZPhi.phi x, accepted_phi radius x hr hx, ?_⟩
  rw [Icosian.toQuaternion_scale, ZPhi.toReal_phi]

theorem toConjugateReal_injective : Function.Injective ZPhi.toConjugateReal := by
  intro x y h
  have hc := ZPhi.toReal_injective h
  have hh := congrArg ZPhi.conj hc
  cases x
  cases y
  simpa only [ZPhi.conj, add_neg_cancel_right, neg_neg] using hh

theorem internalPoint_injective : Function.Injective internalPoint := by
  intro x y h
  have hc (i : Fin 4) := congrFun h i
  have hn : Icosian.numerator x = Icosian.numerator y := by
    apply Icosian.phi4_ext
    all_goals apply toConjugateReal_injective
    · have h0 := hc 0
      norm_num [internalPoint] at h0
      linarith
    · have h1 := hc 1
      norm_num [internalPoint] at h1
      linarith
    · have h2 := hc 2
      norm_num [internalPoint] at h2
      linarith
    · have h3 := hc 3
      norm_num [internalPoint] at h3
      linarith
  apply Icosian.toQuaternion_injective
  simp only [Icosian.toQuaternion, hn]

theorem internalPoint_zero : internalPoint Icosian.zero = 0 := by
  ext i
  fin_cases i <;>
    norm_num [internalPoint, Icosian.numerator, Icosian.zero, Phi4.zero,
      ZPhi.toConjugateReal_add', toConjugateReal_sub, ZPhi.toConjugateReal_mul',
      toConjugateReal_zero]

theorem internalPoint_scale_int (n : ℤ) (x : Icosian) :
    internalPoint (Icosian.scale (ZPhi.ofInt n) x) = (n : ℝ) • internalPoint x := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  ext i
  fin_cases i <;>
    simp only [internalPoint, Icosian.numerator, Icosian.scale, Phi4.scale,
      ZPhi.toConjugateReal_add', toConjugateReal_sub, ZPhi.toConjugateReal_mul',
      toConjugateReal_ofInt] <;>
    norm_num <;> ring

theorem pointSet_zero (radius : ZPhi) (hr : 0 < ZPhi.toReal radius) :
    0 ∈ pointSet radius := by
  refine ⟨Icosian.zero, (accepted_iff _ _).mpr ?_, ?_⟩
  · rw [internalPoint_zero]
    exact window_zero _ hr
  · apply Quaternion.ext
    all_goals norm_num [Icosian.toQuaternion, Icosian.numerator, Icosian.zero, Phi4.zero,
      ZPhi.toReal_add', ZPhi.toReal_sub', ZPhi.toReal_mul', ZPhi.toReal_zero']

private theorem eq_zero_of_nat_bounds (r v : ℝ)
    (h : ∀ n : ℕ, -r < (n : ℝ) * v ∧ (n : ℝ) * v < r) : v = 0 := by
  by_contra hv
  rcases lt_or_gt_of_ne hv with hv | hv
  · obtain ⟨n, hn⟩ := exists_nat_gt (r / (-v))
    have hh := (h n).1
    have hm := (div_lt_iff₀ (by linarith : 0 < -v)).mp hn
    nlinarith
  · obtain ⟨n, hn⟩ := exists_nat_gt (r / v)
    have hh := (h n).2
    have hm := (div_lt_iff₀ hv).mp hn
    linarith

/-- Even one-sided translation preservation forces a zero translation. -/
theorem no_translation (radius : ZPhi) (hr : 0 < ZPhi.toReal radius) (t : Quaternion ℝ)
    (ht : ∀ p ∈ pointSet radius, t + p ∈ pointSet radius) : t = 0 := by
  obtain ⟨u, _, hu⟩ := ht 0 (pointSet_zero radius hr)
  simp only [add_zero] at hu
  have horbit (n : ℕ) : (n : ℝ) • t ∈ pointSet radius := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_smul] using pointSet_zero radius hr
    | succ n ih =>
      have h := ht _ ih
      simpa only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm] using h
  have hbounds (n : ℕ) (i : Fin 4) :
      -ZPhi.toReal radius < (n : ℝ) * internalPoint u i ∧
        (n : ℝ) * internalPoint u i < ZPhi.toReal radius := by
    obtain ⟨v, hv, heq⟩ := horbit n
    have hs : Icosian.toQuaternion (Icosian.scale (ZPhi.ofInt n) u) =
        (n : ℝ) • t := by
      rw [Icosian.toQuaternion_scale, ZPhi.toReal_ofInt, hu]
      norm_cast
    have hveq := Icosian.toQuaternion_injective (heq.trans hs.symm)
    rw [hveq] at hv
    have hb := window_coord_bounds _ _ ((accepted_iff _ _).mp hv) i
    simpa only [internalPoint_scale_int, Pi.smul_apply, smul_eq_mul, Int.cast_natCast] using hb
  have hz : internalPoint u = internalPoint Icosian.zero := by
    rw [internalPoint_zero]
    ext i
    exact eq_zero_of_nat_bounds _ _ (fun n ↦ hbounds n i)
  have hu0 := internalPoint_injective hz
  rw [hu0] at hu
  rw [← hu]
  apply Quaternion.ext
  all_goals norm_num [Icosian.toQuaternion, Icosian.numerator, Icosian.zero, Phi4.zero,
    ZPhi.toReal_add', ZPhi.toReal_sub', ZPhi.toReal_mul', ZPhi.toReal_zero']

end Tessella.Exact.ElserSloane
