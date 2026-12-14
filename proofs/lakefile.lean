import Lake
open Lake DSL

package tessellaProofs

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.37.0-rc2"

@[default_target]
lean_lib TessellaProofs

@[default_target]
lean_lib TessellaComplex

@[default_target]
lean_lib TessellaExact

/-- Exported C entry points over the exact generators; see `TessellaNative/Entry.lean`. -/
@[default_target]
lean_lib TessellaNative where
  roots := #[`TessellaNative.Entry]

/-- Bounds and loop-correspondence proofs for the native exact entry points. -/
@[default_target]
lean_lib TessellaNativeProofs

/-- Exact geometry and SVG emitter for the platform mark; see `docs/BRAND.md`. -/
@[default_target]
lean_lib TessellaLogo where
  roots := #[`TessellaLogo.Geometry, `TessellaLogo.Emit]

/-- Write the Lean-generated platform mark (`--all DIR` writes every exploration candidate). -/
lean_exe emit_tessella_logo where
  root := `TessellaLogo.Emit

/-- Native (non-interpreted) generator benchmark; see `TessellaBench/Native.lean`. -/
lean_exe bench_native where
  root := `TessellaBench.Native

/-- Generate the experimental shader geometry from the periodic specification. -/
lean_exe emit_hex_wgsl where
  root := `TessellaWgsl.Hexagonal
