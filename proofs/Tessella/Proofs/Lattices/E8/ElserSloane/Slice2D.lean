module

public import Tessella.Proofs.Lattices.Coxeter.H4
public import Tessella.Proofs.Lattices.E8.ElserSloane.Delone

/-!
# The decagonal 4D → 2D bridge

The cube of the icosian Coxeter element from {lit}`E8H4Coxeter` is left multiplication by an
order-10 unit icosian {lit}`u`, with physical real part `φ / 2 = cos 36°`. Left multiplication by
{lit}`u` is an isoclinic rotation of physical `ℝ⁴`. Here {lit}`decagonalProjection` is the exact
orthogonal projection onto the {lit}`u`-invariant plane through {lean}`1` and {lit}`u`; all coefficients lie in
`ℚ(√5)`, and the projection commutes with multiplication by {lit}`u`.

Composing the Step 7 root map, the E8 conjugator, the physical quaternion map and this
projection gives an exact `8D → 4D → 2D` hierarchy. On every E8 root, the cube of the fixed
`E8.coxeter` becomes a decagonal rotation in the plane.

{lit}`decagonalSlice` is the part of the Elser–Sloane point set lying in that plane. It is invariant
under the decagonal rotation and golden-ratio inflation and inherits uniform discreteness.
Relative denseness of the slice is not claimed. The projected 4D point set is not claimed to be
Delone. No polygon tiling is constructed.
-/

public section

namespace Tessella.Exact.ElserSloane

open Icosian

/-- An order-10 unit icosian, equal to the negative cube of {name}`coxeterLeft`. -/
@[expose] def decagonalUnit : Icosian := ⟨⟨⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨-2, 1⟩⟩⟩

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

private theorem decagonal_check :
    (decagonalUnit ∈ units && pow coxeterLeft 3 == neg decagonalUnit &&
      pow coxeterRight 3 == neg one && pow decagonalUnit 5 == neg one &&
      pow decagonalUnit 2 != one &&
      mul decagonalUnit decagonalUnit == sub (scale ZPhi.phi decagonalUnit) one &&
      numerator decagonalUnit == ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩⟩) = true := by
  decide +kernel

private theorem decagonal_facts :
    decagonalUnit ∈ units ∧ pow coxeterLeft 3 = neg decagonalUnit ∧
      pow coxeterRight 3 = neg one ∧ pow decagonalUnit 5 = neg one ∧
      pow decagonalUnit 2 ≠ one ∧
      mul decagonalUnit decagonalUnit = sub (scale ZPhi.phi decagonalUnit) one ∧
      numerator decagonalUnit = ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩⟩ := by
  have h := decagonal_check
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem decagonalUnit_mem_units : decagonalUnit ∈ units := decagonal_facts.1

/-- `u⁵ = -1` and `u² ≠ 1`, so {lit}`u` has exact order 10. -/
theorem decagonalUnit_order : pow decagonalUnit 5 = neg one ∧ pow decagonalUnit 2 ≠ one :=
  ⟨decagonal_facts.2.2.2.1, decagonal_facts.2.2.2.2.1⟩

/-- The exact minimal relation `u² = φu - 1`, the cyclotomic relation for `cos 36° = φ / 2`. -/
theorem decagonalUnit_sq :
    mul decagonalUnit decagonalUnit = sub (scale ZPhi.phi decagonalUnit) one :=
  decagonal_facts.2.2.2.2.2.1

theorem toQuaternion_one : toQuaternion one = 1 := by
  apply Quaternion.ext
  all_goals norm_num [toQuaternion, numerator, Icosian.one, ZPhi.toReal_add', ZPhi.toReal_mul',
    ZPhi.toReal_sub', ZPhi.toReal_ofInt, ZPhi.toReal_one, ZPhi.toReal_phi, ZPhi.toReal_zero']

/-- The cube of the icosian Coxeter element is left multiplication by {lit}`u`. -/
theorem h4Coxeter_cube (x : Icosian) : h4Coxeter^[3] x = mul decagonalUnit x := by
  rw [h4Coxeter_iterate, decagonal_facts.2.1, decagonal_facts.2.2.1]
  apply toQuaternion_injective
  rw [toQuaternion_mul, toQuaternion_mul, toQuaternion_mul, toQuaternion_neg, toQuaternion_neg,
    toQuaternion_one, _root_.mul_neg, _root_.mul_one, _root_.neg_mul, neg_neg]

/-- The pure-imaginary part of the physical decagonal unit. -/
@[expose] noncomputable def decagonalAxis : Quaternion ℝ := ⟨0, 0, (1 - ZPhi.golden) / 2, -1 / 2⟩

/-- The physical decagonal unit, {lit}`φ / 2 + axis`. -/
@[expose] noncomputable def decagonalRotation : Quaternion ℝ :=
  ⟨ZPhi.golden / 2, 0, (1 - ZPhi.golden) / 2, -1 / 2⟩

theorem toQuaternion_decagonalUnit : toQuaternion decagonalUnit = decagonalRotation := by
  have h := decagonal_facts.2.2.2.2.2.2
  simp only [toQuaternion, h, decagonalRotation]
  apply Quaternion.ext <;> norm_num [ZPhi.toReal]
  ring

/-- Exact orthogonal projection of physical `ℝ⁴` onto the plane spanned by {lean}`1` and {lit}`u`. -/
@[expose] noncomputable def decagonalProjection (p : Quaternion ℝ) : Quaternion ℝ :=
  (1 / 2 : ℝ) • (p - (4 * (2 + ZPhi.golden) / 5) • (decagonalAxis * p * decagonalAxis))

/-- The plane coordinate along {lit}`u`. -/
@[expose] noncomputable def decagonalCoordinate (p : Quaternion ℝ) : ℝ :=
  4 * (2 + ZPhi.golden) / 5 * ((1 - ZPhi.golden) / 2 * p.imJ - p.imK / 2)

private theorem golden_pow3 : ZPhi.golden ^ 3 = 2 * ZPhi.golden + 1 := by
  linear_combination (ZPhi.golden + 1) * ZPhi.golden_sq

private theorem golden_pow4 : ZPhi.golden ^ 4 = 3 * ZPhi.golden + 2 := by
  linear_combination (ZPhi.golden ^ 2 + ZPhi.golden + 2) * ZPhi.golden_sq

/-- The projection lies in the real span of {lean}`1` and the decagonal unit. -/
theorem decagonalProjection_eq (p : Quaternion ℝ) :
    decagonalProjection p =
      ((p.re - decagonalCoordinate p * ZPhi.golden / 2 : ℝ) : Quaternion ℝ) +
        decagonalCoordinate p • decagonalRotation := by
  apply Quaternion.ext
  all_goals simp only [decagonalProjection, decagonalAxis, decagonalCoordinate,
    decagonalRotation, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, QuaternionAlgebra.re_sub,
    QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
    QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
    QuaternionAlgebra.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
    Quaternion.imK_coe, smul_eq_mul]
  all_goals ring_nf
  all_goals simp only [ZPhi.golden_sq, golden_pow3]
  all_goals ring

/-- The projection fixes the decagonal plane. -/
theorem decagonalProjection_plane (r s : ℝ) :
    decagonalProjection ((r : Quaternion ℝ) + s • decagonalRotation) =
      (r : Quaternion ℝ) + s • decagonalRotation := by
  apply Quaternion.ext
  all_goals simp only [decagonalProjection, decagonalAxis, decagonalRotation,
    QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, QuaternionAlgebra.re_sub,
    QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
    QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
    QuaternionAlgebra.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
    Quaternion.imK_coe, smul_eq_mul]
  all_goals ring_nf
  all_goals simp only [ZPhi.golden_sq, golden_pow3, golden_pow4]
  all_goals ring

theorem decagonalProjection_idem (p : Quaternion ℝ) :
    decagonalProjection (decagonalProjection p) = decagonalProjection p := by
  rw [decagonalProjection_eq p, decagonalProjection_plane]

/-- The kernel of the projection is orthogonal to {lean}`1` and to {lit}`u`. -/
theorem decagonalProjection_orthogonal (p : Quaternion ℝ) :
    (p - decagonalProjection p).re = 0 ∧
      ((p - decagonalProjection p) * star decagonalRotation).re = 0 := by
  constructor
  all_goals simp only [decagonalProjection, decagonalAxis, decagonalRotation,
    QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, QuaternionAlgebra.re_sub,
    QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    smul_eq_mul]
  all_goals ring_nf
  all_goals simp only [ZPhi.golden_sq, golden_pow3, golden_pow4]
  all_goals ring

/-- The projection commutes with the physical decagonal rotation. -/
theorem decagonalProjection_rotate (p : Quaternion ℝ) :
    decagonalProjection (decagonalRotation * p) = decagonalRotation * decagonalProjection p := by
  apply Quaternion.ext
  all_goals simp only [decagonalProjection, decagonalAxis, decagonalRotation,
    QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, QuaternionAlgebra.re_sub,
    QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    smul_eq_mul]
  all_goals ring_nf

theorem decagonalProjection_smul (c : ℝ) (p : Quaternion ℝ) :
    decagonalProjection (c • p) = c • decagonalProjection p := by
  simp only [decagonalProjection, mul_smul_comm, smul_mul_assoc, smul_comm c, smul_sub]

/-- Exact `8D → 4D → 2D` hierarchy: on every E8 root, the cube of the fixed {name}`E8.coxeter` is the
decagonal rotation of the projected physical point. -/
theorem root_decagonal_projection (r : E8.Root) (hr : r ∈ E8.roots) :
    decagonalProjection (toQuaternion (conjugator (rootIcosian (E8.iterateCoxeter r 3)))) =
      decagonalRotation * decagonalProjection (toQuaternion (conjugator (rootIcosian r))) := by
  rw [conjugator_iterate r hr, h4Coxeter_cube, toQuaternion_mul, toQuaternion_decagonalUnit,
    decagonalProjection_rotate]

/-- The Elser–Sloane points lying in the physical decagonal plane. -/
@[expose] noncomputable def decagonalSlice (radius : ZPhi) : Set (Quaternion ℝ) :=
  {p | p ∈ pointSet radius ∧ decagonalProjection p = p}

theorem decagonalSlice_plane (radius : ZPhi) {p : Quaternion ℝ}
    (hp : p ∈ decagonalSlice radius) :
    ∃ r s : ℝ, p = (r : Quaternion ℝ) + s • decagonalRotation := by
  exact ⟨_, _, by rw [← decagonalProjection_eq, hp.2]⟩

/-- The slice has ten-fold rotational symmetry. -/
theorem decagonalSlice_rotate (radius : ZPhi) {p : Quaternion ℝ}
    (hp : p ∈ decagonalSlice radius) : decagonalRotation * p ∈ decagonalSlice radius := by
  refine ⟨?_, by rw [decagonalProjection_rotate, hp.2]⟩
  rw [← toQuaternion_decagonalUnit]
  exact pointSet_mul_left radius _ decagonalUnit_mem_units hp.1

theorem decagonalSlice_inflation (radius : ZPhi) (hr : 0 < ZPhi.toReal radius)
    {p : Quaternion ℝ} (hp : p ∈ decagonalSlice radius) :
    ZPhi.golden • p ∈ decagonalSlice radius :=
  ⟨pointSet_inflation radius hr hp.1, by rw [decagonalProjection_smul, hp.2]⟩

theorem decagonalSlice_uniform_discreteness (radius : ZPhi) (hr : 0 < ZPhi.toReal radius)
    (p q : Quaternion ℝ) (hp : p ∈ decagonalSlice radius) (hq : q ∈ decagonalSlice radius)
    (hpq : p ≠ q) : separation radius ≤ dist p q :=
  uniform_discreteness radius hr p q hp.1 hq.1 hpq

end Tessella.Exact.ElserSloane
