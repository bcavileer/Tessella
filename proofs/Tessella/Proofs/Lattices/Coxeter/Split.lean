module

public import Tessella.Proofs.Lattices.E8.Icosians
public import Tessella.Exact.Lattices.E8.Coxeter

/-!
# The fixed Coxeter action and the icosian splitting

The existing E8 Coxeter element, and its order-ten cube, do not commute with
golden-ratio scalar multiplication in the chosen icosian identification.
An intertwining bridge therefore needs a change of coordinates; invariance
of the current physical/internal splitting cannot be assumed.
-/

public section

namespace Tessella.Exact.Icosian

open Matrix

@[expose] def fixedCoxeter (x : Icosian) : Icosian :=
  ofE8 (rootCoefficients (E8.coxeter (List.ofFn (E8.basis *ᵥ toE8 x))))

@[expose] def fixedCoxeterCube (x : Icosian) : Icosian :=
  ofE8 (rootCoefficients (E8.iterateCoxeter (List.ofFn (E8.basis *ᵥ toE8 x)) 3))

private theorem fixedCoxeter_check :
    (fixedCoxeter (scale ZPhi.phi one) == scale ZPhi.phi (fixedCoxeter one)) = false := by
  decide +kernel

private theorem fixedCoxeterCube_check :
    (fixedCoxeterCube (scale ZPhi.phi one) == scale ZPhi.phi (fixedCoxeterCube one)) = false := by
  decide +kernel

theorem fixed_coxeter_not_phi_linear :
    fixedCoxeter (scale ZPhi.phi one) ≠ scale ZPhi.phi (fixedCoxeter one) := by
  intro h
  have hh := fixedCoxeter_check
  rw [h, beq_self_eq_true] at hh
  contradiction

theorem fixed_coxeter_cube_not_phi_linear :
    fixedCoxeterCube (scale ZPhi.phi one) ≠ scale ZPhi.phi (fixedCoxeterCube one) := by
  intro h
  have hh := fixedCoxeterCube_check
  rw [h, beq_self_eq_true] at hh
  contradiction

end Tessella.Exact.Icosian
