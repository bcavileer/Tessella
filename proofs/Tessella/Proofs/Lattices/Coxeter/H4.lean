module

public import Tessella.Proofs.Lattices.Coxeter.Split
public import Tessella.Proofs.Lattices.E8.IcosianUnits

/-!
# An icosian Coxeter element conjugate to the fixed E8 Coxeter element

The fixed Coxeter element of `Tessella.Exact.E8` does not preserve the icosian
physical/internal splitting ({lit}`E8CoxeterSplit`). This file supplies the bridge:
the two-sided unit multiplication `x ↦ a * x * b`, where {lit}`a` has order 5 and {lit}`b`
has order 6, is golden-ratio linear and therefore preserves that splitting.
An explicit integral E8 isometry conjugates the fixed Coxeter element to it on
all 240 roots. The conjugator and Coxeter data are kernel-checked certificates.
-/

public section

namespace Tessella.Exact.Icosian

open Matrix

/-- An order-5 unit icosian (real part `cos 72°`). -/
@[expose] def coxeterLeft : Icosian := ⟨⟨⟨-1, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩⟩⟩

/-- An order-6 unit icosian (real part `cos 60°`). -/
@[expose] def coxeterRight : Icosian := ⟨⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩⟩

/-- The H4-compatible Coxeter element `x ↦ a * x * b` on the icosian ring. -/
@[expose] def h4Coxeter (x : Icosian) : Icosian := mul (mul coxeterLeft x) coxeterRight

/-- Integral change of E8 simple-root coordinates, found offline and certified below. -/
@[expose] def conjugatorMatrix : E8.IntMatrix :=
  Matrix.of ![![0, 1, 0, 0, 0, -1, 1, 0], ![0, 1, 0, 0, 0, -2, 2, 1],
    ![1, 2, -1, 0, 0, -2, 2, 1], ![1, 2, -1, 0, 1, -4, 3, 2],
    ![1, 1, -1, 0, 1, -3, 3, 1], ![1, 0, -1, 1, 0, -2, 2, 1],
    ![1, 0, -1, 1, 0, -2, 2, 0], ![1, 0, 0, 0, 0, -1, 1, 0]]

/-- The conjugating lattice map, in icosian coordinates. -/
@[expose] def conjugator (x : Icosian) : Icosian := ofE8 (conjugatorMatrix *ᵥ toE8 x)

/-- The Step 7 identification of a doubled E8 root with an icosian. -/
@[expose] def rootIcosian (r : E8.Root) : Icosian := ofE8 (rootCoefficients r)

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem coxeterLeft_mem_units : coxeterLeft ∈ units := by decide +kernel

theorem coxeterRight_mem_units : coxeterRight ∈ units := by decide +kernel

private theorem conjugatorMatrix_gram_check :
    conjugatorMatrixᵀ * E8.gram * conjugatorMatrix = E8.gram := by
  decide +kernel

private def intertwinesCheck (r : E8.Root) : Bool :=
  conjugator (rootIcosian (E8.coxeter r)) == h4Coxeter (conjugator (rootIcosian r))

-- Check half the roots per declaration to reduce peak kernel memory.
private theorem conjugator_intertwines_first :
    (E8.roots.take 120).all intertwinesCheck = true := by decide +kernel

private theorem conjugator_intertwines_rest :
    (E8.roots.drop 120).all intertwinesCheck = true := by decide +kernel

private theorem conjugator_intertwines_check : E8.roots.all intertwinesCheck = true := by
  rw [← List.take_append_drop 120 E8.roots, List.all_append]
  simp [conjugator_intertwines_first, conjugator_intertwines_rest]

private theorem conjugator_roots_check :
    (E8.roots.map fun r ↦ conjugator (rootIcosian r)).isPerm rootShell = true := by
  decide +kernel

private theorem h4Coxeter_proper_powers_check :
    (pow coxeterLeft 30 == one && pow coxeterRight 30 == one &&
      h4Coxeter^[15] (simple 0) != simple 0 && h4Coxeter^[10] (simple 0) != simple 0 &&
      h4Coxeter^[6] (simple 0) != simple 0) = true := by
  decide +kernel

theorem toQuaternion_neg (x : Icosian) : toQuaternion (neg x) = -toQuaternion x := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  apply Quaternion.ext
  all_goals simp only [toQuaternion, QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
    QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg, numerator, neg, Phi4.neg,
    ZPhi.toReal_add', ZPhi.toReal_sub', ZPhi.toReal_mul', ZPhi.toReal_neg', ZPhi.toReal_phi,
    ZPhi.toReal_one, ZPhi.toReal_ofInt, Int.cast_ofNat]
  all_goals ring

/-- The icosian Coxeter element commutes with every golden-ratio scalar. -/
theorem h4Coxeter_scale (s : ZPhi) (x : Icosian) :
    h4Coxeter (scale s x) = scale s (h4Coxeter x) := by
  apply toQuaternion_injective
  simp only [h4Coxeter, toQuaternion_mul, toQuaternion_scale, mul_smul_comm, smul_mul_assoc]

theorem h4Coxeter_add (x y : Icosian) :
    h4Coxeter (add x y) = add (h4Coxeter x) (h4Coxeter y) := by
  apply toQuaternion_injective
  simp only [h4Coxeter, toQuaternion_mul, toQuaternion_add, mul_add, add_mul]

theorem h4Coxeter_phi_linear :
    h4Coxeter (scale ZPhi.phi one) = scale ZPhi.phi (h4Coxeter one) :=
  h4Coxeter_scale _ _

theorem h4Coxeter_units (u : Icosian) (hu : u ∈ units) : h4Coxeter u ∈ units :=
  units_closed _ (units_closed _ coxeterLeft_mem_units _ hu) _ coxeterRight_mem_units

theorem h4Coxeter_norm (x : Icosian) : norm (h4Coxeter x) = norm x := by
  apply ZPhi.toReal_injective
  have hl := (mem_units_iff_norm_one _).mp coxeterLeft_mem_units
  have hr := (mem_units_iff_norm_one _).mp coxeterRight_mem_units
  rw [← physicalNormSq_eq, ← physicalNormSq_eq, ← quaternion_normSq, ← quaternion_normSq,
    h4Coxeter, toQuaternion_mul, toQuaternion_mul, map_mul, map_mul]
  simp only [quaternion_normSq, physicalNormSq_eq, hl, hr, ZPhi.toReal_one, _root_.one_mul,
    _root_.mul_one]

private theorem pow_succ_left (x : Icosian) (n : ℕ) : mul x (pow x n) = pow x (n + 1) := by
  induction n with
  | zero => change mul x one = mul one x; rw [mul_one, one_mul]
  | succ n ih =>
      change mul x (mul (pow x n) x) = mul (pow x (n + 1)) x
      rw [← mul_assoc, ih]

/-- Iterating the Coxeter element multiplies by powers of the two units. -/
theorem h4Coxeter_iterate (n : ℕ) (x : Icosian) :
    h4Coxeter^[n] x = mul (mul (pow coxeterLeft n) x) (pow coxeterRight n) := by
  induction n with
  | zero => change x = mul (mul one x) one; rw [one_mul, mul_one]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      change mul (mul coxeterLeft (mul (mul (pow coxeterLeft n) x) (pow coxeterRight n)))
        coxeterRight = mul (mul (pow coxeterLeft (n + 1)) x) (mul (pow coxeterRight n) coxeterRight)
      rw [← pow_succ_left, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc]

/-- The icosian Coxeter element has exact order 30, the E8 Coxeter number. -/
theorem h4Coxeter_order :
    (∀ x, h4Coxeter^[30] x = x) ∧ h4Coxeter^[15] (simple 0) ≠ simple 0 ∧
      h4Coxeter^[10] (simple 0) ≠ simple 0 ∧ h4Coxeter^[6] (simple 0) ≠ simple 0 := by
  have h := h4Coxeter_proper_powers_check
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, h15⟩, h10⟩, h6⟩ := h
  refine ⟨fun x ↦ ?_, h15, h10, h6⟩
  rw [h4Coxeter_iterate, ha, hb, one_mul, mul_one]

private theorem congruence_form (m : E8.IntMatrix) (n k : E8.IntVector) :
    (m *ᵥ n) ⬝ᵥ E8.gram *ᵥ (m *ᵥ k) = n ⬝ᵥ (mᵀ * E8.gram * m) *ᵥ k := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec n mᵀ, vecMul_transpose]

/-- The conjugator is an isometry of the E8 lattice form. -/
theorem conjugator_isometry (x y : Icosian) :
    weightedInner (conjugator x) (conjugator y) = weightedInner x y := by
  rw [conjugator, conjugator, weightedInner_ofE8, congruence_form, conjugatorMatrix_gram_check,
    ← weightedInner_ofE8, ofE8_toE8, ofE8_toE8]

/-- The conjugator maps the 240 E8 roots bijectively onto the icosian root shell. -/
theorem conjugator_roots :
    (E8.roots.map fun r ↦ conjugator (rootIcosian r)).Perm rootShell :=
  List.isPerm_iff.mp conjugator_roots_check

/-- On every root, the conjugator intertwines the fixed E8 Coxeter element with the icosian
Coxeter element. -/
theorem conjugator_intertwines (r : E8.Root) (hr : r ∈ E8.roots) :
    conjugator (rootIcosian (E8.coxeter r)) = h4Coxeter (conjugator (rootIcosian r)) :=
  eq_of_beq (List.all_eq_true.mp conjugator_intertwines_check r hr)

theorem coxeter_mem_roots (r : E8.Root) (hr : r ∈ E8.roots) : E8.coxeter r ∈ E8.roots :=
  E8.coxeter_permutes_roots.mem_iff.mp (List.mem_map_of_mem hr)

theorem iterateCoxeter_mem_roots (r : E8.Root) (hr : r ∈ E8.roots) (n : ℕ) :
    E8.iterateCoxeter r n ∈ E8.roots := by
  induction n with
  | zero => exact hr
  | succ n ih => exact coxeter_mem_roots _ ih

/-- Every fixed Coxeter orbit of `E8Coxeter.lean` is carried to an icosian Coxeter orbit. -/
theorem conjugator_iterate (r : E8.Root) (hr : r ∈ E8.roots) (n : ℕ) :
    conjugator (rootIcosian (E8.iterateCoxeter r n)) =
      h4Coxeter^[n] (conjugator (rootIcosian r)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact conjugator_intertwines _ (iterateCoxeter_mem_roots r hr n)

end Tessella.Exact.Icosian
