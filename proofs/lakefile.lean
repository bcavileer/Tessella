import Lake
open Lake DSL

package tessellaProofs

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.37.0-rc2"

require subverso from git
  "https://github.com/leanprover/subverso" @ "c0ab2360a335e07b4946d70f641e9c23fbbf3ab0"

/-- Mathlib proofs about the exact and native generators, grouped by domain. -/
@[default_target]
lean_lib TessellaProofs where
  globs := #[.andSubmodules `TessellaProofs]

@[default_target]
lean_lib TessellaExact where
  globs := #[.andSubmodules `TessellaExact]

/-- Exported C entry points over the exact generators; see `TessellaNative/Entry.lean`. -/
@[default_target]
lean_lib TessellaNative where
  roots := #[
    `TessellaNative.Entry,
    `TessellaNative.FloatOf,
    `TessellaNative.QuadraticInt,
    `TessellaNative.Q3,
    `TessellaNative.Zeta8,
    `TessellaNative.Zeta10,
    `TessellaNative.E8,
    `TessellaNative.AmmannBeenker,
    `TessellaNative.AmmannBeenkerWindow,
    `TessellaNative.PeriodicLattice,
    `TessellaNative.Rhombitrihexagonal,
    `TessellaNative.PeriodicGenerator,
    `TessellaNative.PeriodicWgslMetadata,
    `TessellaNative.P1Generator,
    `TessellaNative.P2,
    `TessellaNative.P3
  ]

/-- Exact geometry and SVG emitter for the platform mark; see `docs/BRAND.md`. -/
@[default_target]
lean_lib TessellaLogo where
  roots := #[`TessellaLogo.Geometry, `TessellaLogo.Emit]

/-- Write the Lean-generated platform mark (`--all DIR` writes every exploration candidate). -/
lean_exe emit_tessella_logo where
  root := `TessellaLogo.Emit

/-- Export SubVerso-highlighted proof modules to Tessella's stable source-view schema. -/
lean_exe tessella_source_export where
  root := `TessellaSource.Export

/-- Native (non-interpreted) generator benchmark; see `TessellaBench/Native.lean`. -/
lean_exe bench_native where
  root := `TessellaBench.Native

/-- Generate the experimental shader geometry from the periodic specification. -/
lean_exe emit_hex_wgsl where
  root := `TessellaWgsl.Hexagonal
