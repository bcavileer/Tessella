import Lake
open Lake DSL

package tessellaProofs

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

require lean_vir from git
  "https://github.com/leanprover/lean-vir" @ "v4.36.0"

@[default_target]
lean_lib TessellaProofs

@[default_target]
lean_lib TessellaComplex

@[default_target]
lean_lib TessellaExact

lean_lib TessellaWasm where
  roots := #[`TessellaWasm.Generator]

lean_lib TessellaWasmResources where
  roots := #[`TessellaWasm.Resources]
  needs := #[`+TessellaWasm.Generator:virResourcePack]

lean_exe publish_tessella_wasm where
  root := `TessellaWasm.Publish
