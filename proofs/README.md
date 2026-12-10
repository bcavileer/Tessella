# Lean experiments

This isolated Lean 4.36 project combines exact geometry proofs with a Lean VIR
experiment that exports a proved generator for JavaScript hosts.

## First experiment

`TessellaProofs/P3Area.lean` models the acute-triangle branch of the P3
Robinson-triangle subdivision in `client/src/lib/tilings/penrose.ts`.
For arbitrary real vertices and any real interpolation parameter, it proves
that the sum of the children's signed areas equals the parent's signed area.
The parameter is symbolic, so the identity applies to the ideal exact-real
golden-ratio parameter as well as other interpolation values.

This proves an identity about the Lean model only. It does not verify the
TypeScript implementation, the triangle's golden-ratio shape, the other
subdivision branch, matching rules, or coverage of the plane.

## Layout

- `TessellaProofs` holds proofs over the real numbers and uses Mathlib.
  `TessellaProofs/Plane.lean` has the shared point and area definitions.
- `TessellaExact` is for exact integer models. It imports nothing from
  Mathlib, so it builds without compiling Mathlib.
- `TessellaWasm` exports the exact 3.4.6.4 generator as Lean IR for the Lean VIR
  WebAssembly interpreter.

## Build

From this directory, run:

```sh
sh get-mathlib-cache.sh   # download prebuilt Mathlib; re-run after adding a Mathlib import
lake build                # default proof libraries
lake build TessellaExact  # only the Mathlib-free library
lake build TessellaWasmResources
```

## Lean-to-WebAssembly experiment

`TessellaExact/Q3.lean` and `TessellaExact/Rhombitrihexagonal.lean` define the
exact 3.4.6.4 generator. Coordinates use integer pairs representing
`(a + b * sqrt 3) / 2`. The exact library proves regular edge lengths and
angles, and that every base-cell edge has a reversed partner in the adjacent
cells.

`TessellaProofs/Q3Real.lean` proves that the exact coordinate mapping preserves
arithmetic and is injective as real numbers. Selected algebraic steps use
`grind`; finite coordinate checks use kernel-checked simplification and
`decide`.

`TessellaWasm/Generator.lean` exports that same generator to Lean VIR. The
project pins Lean VIR v4.36.0, matching this Lean toolchain. Publish the runtime,
program and manifest assets with:

```sh
node ../scripts/ensure-lean-assets.mjs
```

The script publishes the VIR runtime and IR package under the gitignored
`generated/lean-vir` directory. Vite serves those files in development and
copies them into production output; Cloudflare Workers bundle a static runtime
module and package bytes from the same generated directory.

This experiment proves regular edge lengths and angles, reverse edge partners
in a surrounding exact patch, and the exact coordinate interpretation. It does
not yet prove the vertex configuration or complete coverage of the plane.
