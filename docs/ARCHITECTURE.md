# Architecture

Tessella is a static React/TypeScript application built with Vite. A separate
Cloudflare Worker provides wallpaper generation and geometry inspection; the
site, Worker and CLI share geometry and inspection logic.

The [tiling registry](../client/src/lib/tilings/index.ts) connects pure geometry
generators with pattern metadata and controls. Rendering consumes generated
tiles independently of their construction.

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

## Exact generators and backend boundary

The [Lean project](../proofs/README.md) contains proofs and executable
generators. P2 and P3 use integer coefficients in `ℤ[ζ₁₀]`; the periodic
generator uses exact lattice cells before conversion and transformation to
floating-point output. Ammann–Beenker selects multigrid intersections with
floating-point arithmetic, then constructs tiles exactly over `ℤ[ζ₈]`.
Its per-tile geometry is proved, but its Float selection and global tiling
validity are not. Parametric truncated-square vertices are computed at
the Float boundary. The proofs concern the stated mathematical models and generators, not
the entire TypeScript rendering path or floating-point equivalence. In
particular, the Float-box-pruned exact P2 generator does not have the unpruned
generator's pairing theorem.

The [native entry points](../proofs/TessellaNative/Entry.lean) export P2, P3,
Ammann–Beenker and all ten periodic tilings through a [C bridge](../native/bridge.c). The
[WebAssembly build](../scripts/build-lean-wasm.mjs) compiles Lean-generated C,
the required runtime and the bridge into `lean-native/tessella-core.wasm`.
The [loader](../client/src/lib/lean-native.ts) initializes the runtime and
copies each result out of WebAssembly memory.

The [backend contract](../client/src/lib/tilings/generator-boundary.ts) describes
P2, P3, Ammann–Beenker and periodic requests and flat `Float64` tile records. The
[TypeScript and compiled-Lean adapters](../client/src/lib/tilings/generator-backends.ts)
implement it. The boundary helper supports an explicit fallback when a preferred
backend is unavailable or fails. The interactive registry still generates
geometry with TypeScript; the compiled-Lean backend is available for experiments
and conformance tests, not automatically selected by the renderer.

[Inspection](API.md#inspection) and geometry tests check bounded samples;
backend conformance tests compare the implementations.

See [development](DEVELOPMENT.md) for setup and testing and
[performance](PERFORMANCE.md) for measurement guidance.
