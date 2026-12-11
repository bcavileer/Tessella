import Lake
open Lake DSL

package tessellaWasm

require tessellaProofs from "../proofs"

require lean_vir from git
  "https://github.com/leanprover/lean-vir" @ "v4.36.0"

@[default_target]
lean_lib TessellaWasm where
  roots := #[`TessellaWasm.Generator]

@[default_target]
lean_lib TessellaWasmResources where
  roots := #[`TessellaWasm.Resources]
  needs := #[`+TessellaWasm.Generator:virResourcePack]

@[default_target]
lean_exe publish_tessella_wasm where
  root := `TessellaWasm.Publish
