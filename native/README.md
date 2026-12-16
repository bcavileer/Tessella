# Native core

The exact Lean generators, exported to a C host with one small bridge. The same
core runs in a browser through WebAssembly (`npm run build:wasm` compiles Lean's
runtime, the generated C and the bridge) and natively for testing.

| File | Role |
| --- | --- |
| `../proofs/Tessella/Native/Entry.lean` | Umbrella `@[export]` entry point (re-exporting per-domain `Tilings/Entry.lean` and `Lattices/Entry.lean`) returning flat tile buffers in the generator boundary format. Depends only on `Tessella.Exact` (`Init` and `Std`, no Mathlib). |
| `bridge.c` | Initialises the Lean runtime once, calls an entry point, keeps the result alive and hands the host a pointer and a length. |
| `smoke.c` | Native test driver for the bridge. |

## Entry points and bridge API

Output is one flat array of doubles, `[kind, vertexCount, x0, y0, ..., xN, yN]`
per tile, except for the separate E8 graph entry described below. Kind for 3.4.6.4 is `0` hexagon, `1` square, `2` triangle; for P2 it is
`0` kite, `1` dart. P2 generates the exact wheel at radius 1, rotates it exactly by a
whole number of 36° steps (multiplication by `ζ₁₀ ^ k`), and prunes against a
host-aligned box in that unit space; `scale` applies only when exact coordinates
become floats, so no float rotation is involved.

`tessella_run_e8_graph` emits a versioned graph, not tile records:
`[1, 240, 6720, coordinates..., endpoints..., orbit...]`. Coordinates are
240 eight-component doubled integer roots; endpoints are 6,720 ordered
index pairs `(i, j)` with `i < j`; the final 30 indices give the orbit of
the first simple root under successive Coxeter steps. The buffer contains
15,393 doubles. The browser validates the record before narrowing to GPU
types, and copies it before releasing the Lean result.

`tessella_run_periodic` covers the eleven periodic registry entries in order:
square `0`, triangular `1`, hexagonal `2`, truncated square `3`, trihexagonal
`4`, elongated triangular `5`, snub hexagonal `6`, truncated hexagonal `7`,
snub square `8`, rhombitrihexagonal `9`, and truncated trihexagonal `10`.
Variant `0` is the default;
triangular variants `1` and `2` are isosceles and scalene, hexagonal variant
`1` is flat, and snub variant `1` is left-handed. Other tilings require
variant `0`. `param` is the truncation level for truncated square and must be
finite for all tilings. The result includes padded cells; the adapter filters
them against the requested bounds. The cell limit is supplied by the host:
the browser currently uses 500,000 cells and the Cloudflare Worker uses
100,000. These are runtime resource policies, not mathematical bounds.

`tessella_run_ammann_beenker` selects grid intersections with Float arithmetic
and constructs each tile in `ℤ[ζ₈]` before converting to doubles. Kind `0` is
a square and `1` a rhombus. The caller supplies the effective adaptive tile
size; the adapter preserves separate generation and detail bounds and removes
tiles outside the generation bounds. The near-integer ambiguity check is
conservative but not a certified floating-point error bound.

`tessella_run_ammann_beenker_window` uses exact integer window comparisons
with four signed shift numerators over 10,000. Boundary ties use a fixed
infinitesimal direction. The viewport query uses Float arithmetic; its
completeness is not proved.

`tessella_run_penrose_p1` substitutes a star seed in doubled `ℤ[ζ₁₀]`
coordinates. Exact keys deduplicate tiles and exact arithmetic tests diamond
candidate containment; Float bounds prune the growing patch. Kind `0` is a
pentagon, `1` a star, `2` a boat, and `3` a diamond. The host supplies the
effective edge and seed depth; the adapter preserves the reference detail area.
The seed-depth and Float-pruning coverage are not formally proved.

| C function (bridge) | Returns |
| --- | --- |
| `int tessella_init(void)` | `0` on success; called by the others on first use |
| `int32_t tessella_run_e8_graph(void)` | number of doubles, or `-1` for initialisation failure |
| `int32_t tessella_run_periodic(id, variant, param, minX, minY, maxX, maxY, tileSize, maxCells)` | number of doubles (which may be zero), `-1` for initialisation failure, or `-2` for invalid input, unsafe coordinates or more than the host-supplied positive 32-bit lattice-cell limit |
| `int32_t tessella_run_ammann_beenker(minX, minY, maxX, maxY, tileSize)` | number of doubles, `-1` for initialisation failure, or `-2` for invalid/unsafe input, ambiguous grid selection, more than 500,000 candidate intersections or more than 150,000 retained tiles |
| `int32_t tessella_run_ammann_beenker_window(minX, minY, maxX, maxY, tileSize, s0, s1, s2, s3)` | number of doubles, `-1` for initialisation failure, or `-2` for invalid/unsafe input, shift numerators outside ±2,000,000,000, more than 1,000,000 base candidates or more than 150,000 retained tiles |
| `int32_t tessella_run_penrose_p1(edge, depth, minX, minY, maxX, maxY)` | number of doubles, `-1` for initialisation failure, or `-2` for invalid input, depth outside 1–24, unsafe coordinates or resource limits (50,000 retained tiles, 200,000 temporary children) |
| `int32_t tessella_run_penrose_p2(scale, rotationSteps, depth, minX, minY, maxX, maxY)` | number of doubles, `-1` for initialisation failure, or `-2` for non-finite input, an inverted box, a non-positive scale, a rotation that is not a whole number from 0 to 9, depth above 48 or a level retaining more than 1,000,000 halves |
| `int32_t tessella_run_penrose_p3(scale, rotationSteps, depth, minX, minY, maxX, maxY)` | same bounds and refusal contract as P2 |
| `const double *tessella_result(void)` | pointer to the doubles of the latest result |
| `void tessella_release(void)` | frees the latest result |

Under WebAssembly the pointer is an offset into linear memory. View or copy it
before anything that can grow the memory.

## Scripts

- `npm run native:smoke` compiles the generated C and `bridge.c` with Lean's own
  toolchain into a native program, runs it, and compares float count, tile
  count and a coordinate checksum with `bench_native` on identical inputs. It
  also checks every periodic variant, P1, Ammann–Beenker, and representative refusal cases.
- `npm run native:audit` lists the symbols the generated C needs from outside
  itself: which Lean runtime objects, `Init` and `Std` modules a WebAssembly
  build must compile, which runtime symbols need shims there, and what is left
  for wasi-libc. Pass `-- --json FILE` to save the full report.
- `npm run native:leaks` builds the same runtime configuration as a 32-bit native
  program and runs it under Valgrind, failing if retained heap grows between 1 and
  5 calls. It prints per-generator and per-call progress. It is 32-bit because
  WebAssembly is: a leak in Lean 4.36's generated
  code appeared only there. It needs Valgrind and a 32-bit toolchain, installed by
  `bash .devcontainer/setup-profiling.sh`; nothing else (build, tests, CI) does.
  The unit tests also fail if the WebAssembly module's memory keeps growing,
  including on deep high-precision paths. Those paths are not included in the
  shorter Valgrind run.

The first two build the Lean side first (`lake build Tessella.Native bench_native` in
`proofs/`). The generated C is never committed: it is regenerated from the Lean
source, so what runs is what was proved.
