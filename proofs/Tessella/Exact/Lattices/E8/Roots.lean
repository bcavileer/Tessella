module

public import Tessella.Exact.Lattices.E8.Graph

/-! Kernel-checked finite root-shell certificates. -/

public section

namespace Tessella.Exact.E8

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem integer_roots_count : (shell [-2, 0, 2]).length = 112 := by decide +kernel

theorem half_integer_roots_count : (shell [-1, 1]).length = 128 := by decide +kernel

theorem roots_nodup : roots.Nodup := by decide +kernel

theorem roots_count : roots.length = 240 := by decide +kernel

theorem simpleRoots_are_roots : ∀ root ∈ simpleRoots, root ∈ roots := by decide +kernel

theorem coxeterOrbit_valid :
    coxeterOrbit.length = 30 ∧ coxeterOrbit.Nodup ∧
      (∀ root ∈ coxeterOrbit, root ∈ roots) ∧
      iterateCoxeter simpleRoots.head! 30 = simpleRoots.head! := by
  decide +kernel

end Tessella.Exact.E8
