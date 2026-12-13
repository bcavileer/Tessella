module

public import TessellaExact.E8Roots

/-! Kernel-checked Coxeter action on the finite E8 shell. -/

public section

namespace TessellaExact.E8

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem coxeter_permutes_roots : (roots.map coxeter).Perm roots := by
  decide +kernel

theorem coxeterOrbitIndices_valid :
    coxeterOrbitIndices.length = 30 ∧ coxeterOrbitIndices.Nodup ∧
      ∀ index ∈ coxeterOrbitIndices, index < roots.length := by
  decide +kernel

end TessellaExact.E8
