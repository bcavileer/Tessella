module

public import Tessella.Exact.Lattices.E8.Roots

/-! Kernel-checked Coxeter action on the finite E8 shell. -/

public section

namespace Tessella.Exact.E8

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem coxeter_permutes_roots : (roots.map coxeter).Perm roots := by
  decide +kernel

theorem coxeterOrbitIndices_valid :
    coxeterOrbitIndices.length = 30 ∧ coxeterOrbitIndices.Nodup ∧
      ∀ index ∈ coxeterOrbitIndices, index < roots.length := by
  decide +kernel

end Tessella.Exact.E8
