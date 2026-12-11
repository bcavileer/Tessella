import Lake
open Lake DSL

package tessellaProofs

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target]
lean_lib TessellaProofs

@[default_target]
lean_lib TessellaComplex

@[default_target]
lean_lib TessellaExact
