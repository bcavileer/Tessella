module

public import Tessella.Proofs.Lattices.E8.Icosians

/-! # Generator certificates for the unit icosians -/

public section

namespace Tessella.Exact.Icosian

open Matrix

@[expose] def generatorI : Icosian := ⟨⟨0, ZPhi.one, 0, 0⟩⟩
@[expose] def generatorJ : Icosian := ⟨⟨0, 0, 0, ZPhi.one⟩⟩

@[expose] def generatorOrbit : Nat → List Icosian
  | 0 => [one]
  | n + 1 =>
    let xs := generatorOrbit n
    (xs ++ xs.map (mul generatorI) ++ xs.map (mul generatorJ)).eraseDups

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem generators_preserve_units :
    ∀ u ∈ units, mul generatorI u ∈ units ∧ mul generatorJ u ∈ units := by
  decide +kernel

theorem generator_orbit_covers_units :
    ∀ u ∈ units, u ∈ generatorOrbit 12 := by
  decide +kernel

theorem orbit_mul_mem_units (n : Nat) (v : Icosian) (hv : v ∈ units) :
    ∀ u ∈ generatorOrbit n, mul u v ∈ units := by
  induction n with
  | zero =>
    intro u hu
    simp only [generatorOrbit, List.mem_singleton] at hu
    subst u
    simpa only [one_mul] using hv
  | succ n ih =>
    intro u hu
    simp only [generatorOrbit, List.mem_eraseDups, List.mem_append, List.mem_map] at hu
    rcases hu with (hu | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
    · exact ih u hu
    · rw [mul_assoc]
      exact (generators_preserve_units _ (ih w hw)).1
    · rw [mul_assoc]
      exact (generators_preserve_units _ (ih w hw)).2

theorem units_closed : ∀ u ∈ units, ∀ v ∈ units, mul u v ∈ units := by
  intro u hu v hv
  exact orbit_mul_mem_units 12 v hv u (generator_orbit_covers_units u hu)

private theorem phi_units_norm_check :
    (units.all fun u ↦ norm (scale ZPhi.phi u) == ZPhi.add ZPhi.phi ZPhi.one) = true := by
  decide +kernel

theorem phi_units_norm :
    ∀ u ∈ units, norm (scale ZPhi.phi u) = ZPhi.add ZPhi.phi ZPhi.one := by
  intro u hu
  exact (ZPhi.beq_iff_eq _ _).mp (List.all_eq_true.mp phi_units_norm_check u hu)

theorem normalized_shell_radii (u : Icosian) (hu : u ∈ units) :
    physicalNormSq u = 1 ∧ physicalNormSq (scale ZPhi.phi u) = ZPhi.golden ^ 2 := by
  rw [physicalNormSq_eq, physicalNormSq_eq, units_norm u hu, phi_units_norm u hu]
  simp only [ZPhi.toReal_one, ZPhi.toReal_add, ZPhi.toReal_phi, ZPhi.golden_sq, and_self]

theorem norm_one_weighted (x : Icosian) (hx : norm x = ZPhi.one) :
    weightedInner x x = 2 := by
  rw [weightedInner_eq, numerator_norm, hx]
  rw [ZPhi.mul_a]
  norm_num [ZPhi.ofInt, ZPhi.one]

theorem norm_one_mem_units (x : Icosian) (hx : norm x = ZPhi.one) : x ∈ units := by
  let n := toE8 x
  let v := E8.basis *ᵥ n
  have he : E8.place n = (1 / 2 : ℝ) • E8.castVector v := by
    ext i
    simp only [E8.place, v, E8.castVector, E8.castMatrix, mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, Matrix.map_apply]
    push_cast
    rfl
  have hn : E8.place n ⬝ᵥ E8.place n = 2 := by
    rw [← lattice_isometry, ofE8_toE8]
    exact norm_one_weighted x hx
  have hv : E8.coordinateNormSq (List.ofFn v) = 8 := by
    have h := E8.double_norm v
    rw [← he, hn] at h
    have : ((E8.coordinateNormSq (List.ofFn v) : ℕ) : ℝ) = 8 := by linarith
    exact_mod_cast this
  have hr : List.ofFn v ∈ E8.roots :=
    (E8.root_shell_double v).mpr ⟨⟨n, he⟩, hv⟩
  have hm : x ∈ mappedRoots := by
    apply List.mem_map.mpr
    refine ⟨List.ofFn v, hr, ?_⟩
    rw [show rootCoefficients (List.ofFn v) = n from rootCoefficients_basis n]
    exact ofE8_toE8 x
  have hs : x ∈ rootShell := roots_correspond.mem_iff.mp hm
  simp only [rootShell, List.mem_append, List.mem_map] at hs
  rcases hs with hu | ⟨u, hu, rfl⟩
  · exact hu
  · have h := phi_units_norm u hu
    rw [hx] at h
    have : ZPhi.add ZPhi.phi ZPhi.one ≠ ZPhi.one := by
      intro heq
      have hb := congrArg ZPhi.b heq
      norm_num [ZPhi.add, ZPhi.phi, ZPhi.one] at hb
    exact False.elim (this h.symm)

theorem mem_units_iff_norm_one (x : Icosian) : x ∈ units ↔ norm x = ZPhi.one :=
  ⟨units_norm x, norm_one_mem_units x⟩

theorem one_mem_units : one ∈ units := by decide +kernel

/-- The 120 norm-one icosians, with quaternion multiplication. -/
abbrev UnitIcosian := { x : Icosian // x ∈ units }

instance : Group UnitIcosian where
  one := ⟨one, one_mem_units⟩
  mul x y := ⟨mul x.1 y.1, units_closed x.1 x.2 y.1 y.2⟩
  inv x := ⟨conjugate x.1, (units_inverse x.1 x.2).1⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  inv_mul_cancel x := Subtype.ext (units_inverse x.1 x.2).2.2

noncomputable instance : Fintype UnitIcosian :=
  Fintype.ofList units.attach (by intro x; simp)

theorem unit_group_card : Fintype.card UnitIcosian = 120 := by
  change units.attach.toFinset.card = 120
  rw [List.toFinset_card_of_nodup units_nodup.attach, List.length_attach, units_count]

theorem unit_quaternion_norm (x : UnitIcosian) :
    Quaternion.normSq (toQuaternion x.1) = 1 := by
  rw [quaternion_normSq, physicalNormSq_eq, units_norm x.1 x.2, ZPhi.toReal_one]

theorem unit_quaternion_mul (x y : UnitIcosian) :
    toQuaternion (x * y).1 = toQuaternion x.1 * toQuaternion y.1 :=
  toQuaternion_mul x.1 y.1

theorem unit_quaternion_injective :
    Function.Injective (fun x : UnitIcosian ↦ toQuaternion x.1) := by
  intro x y h
  exact Subtype.ext (toQuaternion_injective h)

theorem euclidean_shell_radii (u : Icosian) (hu : u ∈ units) :
    orthogonalPhysical u ⬝ᵥ orthogonalPhysical u = 1 - 1 / √5 ∧
      orthogonalPhysical (scale ZPhi.phi u) ⬝ᵥ orthogonalPhysical (scale ZPhi.phi u) =
        (1 - 1 / √5) * ZPhi.golden ^ 2 := by
  rw [orthogonalPhysical_normSq, orthogonalPhysical_normSq]
  obtain ⟨h1, h2⟩ := normalized_shell_radii u hu
  rw [h1, h2]
  constructor <;> ring

theorem root_shell_iff (x : Icosian) :
    x ∈ rootShell ↔ ∃ r ∈ E8.roots, ofE8 (rootCoefficients r) = x := by
  rw [← roots_correspond.mem_iff]
  exact List.mem_map

theorem root_map_injective (r s : E8.Root) (hr : r ∈ E8.roots) (hs : s ∈ E8.roots)
    (h : ofE8 (rootCoefficients r) = ofE8 (rootCoefficients s)) : r = s := by
  have hc := congrArg toE8 h
  simp only [toE8_ofE8] at hc
  rw [← root_coefficients_reconstruct r hr, ← root_coefficients_reconstruct s hs, hc]

end Tessella.Exact.Icosian
