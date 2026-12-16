# Architecture

Tessella is a static React/TypeScript application built with Vite. A separate
Cloudflare Worker provides wallpaper generation and geometry inspection; the
site, Worker and CLI share geometry and inspection logic.

The [tiling registry](../client/src/lib/tilings/index.ts) connects pattern
metadata and controls to the shared Lean/WebAssembly generator. Rendering
consumes generated tiles independently of their construction.

P2/P3 use Robinson half-triangle substitution and merge halves into full tiles.
Their world-space scale depends on tile size and detail, not zoom. A reusable,
cancellable Worker prepares interactive geometry. WebGPU or WebGL2 can render
fills, Canvas composes the grid, and Canvas is the fallback. Experimental GPU
subdivision is not the interactive geometry path. For GPU-composited frames,
Canvas skips groups of grid strokes only when their bounds are outside the
staging canvas; visible strokes retain their original order.

Grout exposes background between shrunken fills; grid overlays the original
boundaries at screen-constant width. Canvas, GPU, SVG, permalink and applicable
Worker paths need consistent geometry, transforms and appearance. P1 polygons
can be concave.

## Publication and figures

The React application exposes the book index, Book I Chapters/Explore/Proof
Scope lenses, and the Book II E8 explorer through the routes in
[`App.tsx`](../client/src/App.tsx). Book I Parts and Chapters are backed by the
catalog in [`book-1.ts`](../client/src/lib/book/book-1.ts); a Chapter Figure
pins a reproducible `TilingState`, exposes only its declared controls, and
serializes the live state plus its figure id when opening Explore or Proof
Scope. Embedded tiling figures reuse `TilingCanvas` with its overlay controls
disabled; the canvas component disposes its interactive GPU runtime when it
unmounts. Chapter teaching instruments instead live in
[`components/book/interactives/`](../client/src/components/book/interactives/)
and keep their experiment state separate from Explore and Proof Scope.

The router's [scroll manager](../client/src/lib/navigation-scroll.ts) keeps a
position per history entry. `history.state` holds only the entry key; the
positions are kept in `sessionStorage` (at most 100), so reloads and
Back/Forward restore them. It waits for lazy route content before restoring
or landing at an anchor; changing permalink settings in place doesn't reset
scroll. Lean citations use Back when the preceding entry matches the return
destination and otherwise link to an anchored chapter or Proof Scope section.

Feature-organized Playwright browser tests live under `e2e/specs/` (`ui`
project), renderer fallback and limit checks live under `e2e/runtime/`
(`runtime` project), and WebGPU/WebGL2 parity, Penrose composite, E8, and
generated WGSL specs live under `e2e/gpu/` (`gpu` project). Multi-build PWA
offline/update checks and local Wrangler Worker API checks stay in dedicated
harnesses under `e2e/harnesses/`. Vitest covers pure unit (`*.test.ts`), React
component (`*.test.tsx`), and native/Wasm (`*.native.test.ts`) suites.

## Exact generators and backend boundary

The [Lean project](../proofs/README.md) contains proofs and executable
generators. P1, P2 and P3 use integer coefficients in `ℤ[ζ₁₀]`; the periodic
generator uses exact lattice cells before conversion and transformation to
floating-point output. Ammann–Beenker defaults to a four-dimensional
cut-and-project generator with an exact integer acceptance window and two
phason controls; the Float multigrid construction remains selectable. Both
construct tiles over `ℤ[ζ₈]`. Per-tile geometry and exact integer-box
enumeration are proved. For every exact shift, including singular tie-break
cases, accepted cut-and-project renderer-vertex polygons cover the plane with
pairwise-disjoint interiors. Float viewport-query completeness and Float
output accuracy remain unproved. Parametric truncated-square vertices are computed at
the Float boundary. The proofs concern the stated mathematical models and generators, not
the entire TypeScript rendering path or floating-point equivalence. In
particular, the Float-box-pruned exact P2 generator does not have the unpruned
generator's pairing theorem. Large cyclotomic coefficients are combined with
128-bit fixed-point trigonometric approximations before conversion to Float to
avoid catastrophic cancellation at distant viewports. This numerical
conversion and Float pruning are tested, not formally error-bounded.

P1 deduplicates exact centers and rotations and tests candidate containment
with integer arithmetic. Its pruning still uses Float bounds. The exact
individual outline edges are proved, but the substitution and resulting patch
coverage and non-overlap are not. Modeled substitution-path centers and vertices
fit signed 64 bits through depth 24, and the executable generator and native
export are proved to return only tiles with those bounds. This does not bound
every intermediate arbitrary-precision computation. Independent geometry and
pruning regression tests sample the compiled generator.

The [native entry points](../proofs/TessellaNative/Entry.lean) export P1, P2, P3,
Ammann–Beenker and all eleven periodic tilings through a [C bridge](../native/bridge.c). The
[WebAssembly build](../scripts/build-lean-wasm.mjs) compiles Lean-generated C,
the required runtime and the bridge into `generated/lean-native/tessella-core.wasm`.
Vite emits a hashed Wasm asset for browser loading; the Cloudflare Worker
imports the original generated module. The [loader](../client/src/lib/native/lean-native.ts)
initializes the runtime and copies each result out of WebAssembly memory.

The [generator boundary](../client/src/lib/tilings/generator-boundary.ts)
defines requests and flat `Float64` records for P1, P2, P3, Ammann–Beenker and
periodic tilings. The registry calls the compiled Lean/WebAssembly core directly;
there is no TypeScript generator or automatic generation fallback. Invalid
requests and resource-limit refusals are surfaced to the host. GPU paths can
consume validated flat records directly, avoiding a temporary object scene.

The default WebGPU path renders all eleven periodic tilings directly with WGSL
when supported; `?periodicWgsl=0` disables it for comparison or troubleshooting.
Lean emits WGSL vertex functions, cell topology and lattice
metadata from the periodic specifications and shared generator transforms.
Vite bundles the generated shaders and metadata into hashed JavaScript chunks.
Continuous truncated squares use a cell builder shared with the CPU generator.
The host rebases lattice coordinates in `f64`, bounds `i32` indices and draws
only the current visible window; grout shrinks fills, while owned edges overlay
the original grid. The tile count is reported as unavailable
because this path does not materialize or filter the Wasm tile records.
Missing or mismatched generated assets, unavailable WebGPU, unsupported
color/grid modes, oversized windows and precision or edge-key limits return to
the existing Wasm renderer. The asset checksum detects mismatched build
outputs, not malicious tampering. Canvas, export, inspection and Worker paths
continue to use Wasm. Periodic CPU generation retries with a small edge-safe
margin if the normal navigation buffer exceeds the Wasm cell limit. The WGSL
path has separate one-million-cell and three-million-instance draw limits;
its padded reuse coverage is not subject to the Wasm limit.

Lean proves idealized quadratic expression correspondence and the hexagonal
integer intermediate bounds, and checks edge ownership for the ten fixed
specifications. These checks do not verify the WGSL printer, GPU
implementation or floating-point accuracy.
The WebGPU parity tests sample those remaining boundaries; they are not proofs.
See [performance](PERFORMANCE.md) for the software-renderer benchmark and its
limitations.

`gpu-penrose-compute.ts` is benchmark-only and is imported only by
`gpu-benchmark.ts`; product use requires patch-equivalence verification.

The production service worker uses Workbox precaching for offline operation,
including the hashed Wasm and shader chunks. A waiting update is activated
only after confirmation; all open Tessella tabs then reload. Offline startup
requires an earlier successful online installation.

[Inspection](API.md#inspection) and geometry tests check bounded samples of
native output. These tests are regression checks, not proofs of global coverage
or floating-point equivalence.

See [development](DEVELOPMENT.md) for setup and testing and
[performance](PERFORMANCE.md) for measurement guidance.
