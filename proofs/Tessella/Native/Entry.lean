module

public import Tessella.Native.Tilings.Entry
public import Tessella.Native.Lattices.Entry
public import Tessella.Native.Polytopes.Entry

/-!
# Umbrella native core entry point

Initializes every native generator domain for the combined WebAssembly core.
Each domain also exposes its own {lit}`Entry` module (`Tilings.Entry`, `Lattices.Entry`)
so future builds can split per-series WebAssembly modules without reorganizing Lean.
-/
