# Architecture

Tessella is a static React/TypeScript application built with Vite. A separate
Cloudflare Worker provides wallpaper generation and geometry inspection; the
site, Worker and CLI share geometry and inspection logic.

The [tiling registry](../app/src/tilings/generate/registry.ts) connects pattern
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

Tessella's editorial hierarchy is **Series → Book → Part → Chapter**, overlaid
with a non-exclusive, many-to-many **MSC2020** subject graph (verified against
[`references/MSC_2020.csv`](../references/MSC_2020.csv)). The hierarchy is the folder tree under
[`app/src/content/`](../app/src/content/): a series folder holds book folders,
a book folder holds a `book.ts` declaring its parts, and each chapter is one
file in the book's `chapters/` folder. A name is written once, as the key
under its parent (the book slug under its series, the part key under its book,
the chapter name under its part); order is insertion order and numbers
("Geometry I", "1.1") are computed from position. [`catalog/`](../app/src/catalog/)
turns that data into lookups and URLs. Only books with authored content or a
live explorer appear in the catalog; planned series stay in
[`ROADMAP.md`](ROADMAP.md).

Series are permanent macro-level branches of mathematics, keyed by their
MSC2020 primary-class prefixes. The current target map is:

| Series | Slug | MSC2020 classes |
| --- | --- | --- |
| Foundations, Logic & Verification | `foundations` | `03`, `68V` |
| Algebra | `algebra` | `06`, `08`, `12`–`22` |
| Number Theory | `number-theory` | `11` |
| Discrete Mathematics & Combinatorics | `discrete` | `05` |
| Geometry | `geometry` | `51`–`53` |
| Topology | `topology` | `54`–`58` |
| Analysis | `analysis` | `26`–`33`, `40`–`47` |
| Differential Equations & Dynamics | `dynamics` | `34`, `35`, `37`, `49` |
| Probability & Statistics | `probability` | `60`, `62` |
| Computation & Numerical Analysis | `computation` | `65`, `68` |
| Mathematical Physics & Applied Math | `applied` | `70`–`94` |

Only series with published books are instantiated; the remaining branches are
not empty catalog entries or stub folders. No `Misc` series is planned:
general and historical material belongs in Field Notes or Foundations, while
bridge fields have one primary Series and secondary MSC2020 codes. Algebraic
Geometry (`14`) or optimization/operations research (`90`–`94`) are possible
future seams, not additional active series.

Routes in [`App.tsx`](../app/src/App.tsx): `/` for the Series-grouped index,
`/books/:book`, `/books/:book/parts/:part`,
`/books/:book/chapters/:chapter`, `/instruments/:slug`, `/proofs` and
`/source/:module`. Chapter URLs and `[[book/chapter]]` links are Book-rooted,
so moving a book between Series does not change its permalinks. Instruments
have stable top-level slugs; books list the shared instrument slugs in
`Book.instruments`, and `?book=<slug>&figure=<chapter>` supplies optional
context and a pinned figure. [`instrument-page.tsx`](../app/src/reader/instrument-page.tsx)
maps each slug to its component, so books share one implementation. The index
filters by MSC2020 subject through
[`subject-filter.tsx`](../app/src/reader/subject-filter.tsx): a searchable list
grouped by area that offers only areas and codes with published books. The
filter lives in the URL as `?msc=<code|area>` (`52C23` or `52-XX`), so links,
Back and the logo all agree with what is on screen. The header's Books switcher
([`book-switcher.tsx`](../app/src/site/book-switcher.tsx)) is a search-first
jump between books; the index remains the place to browse them all. A chapter
figure pins a reproducible `TilingState`, exposes only its declared controls,
and serializes the live state plus `?figure=<chapter>` when opening the
Workbench with that book's slug; figures reuse `TilingCanvas` with overlay
controls disabled. Book, part, chapter, instrument and proof pages load behind
route-level dynamic imports. Individual chapter instruments are dynamic imports
too; their reusable stage, snapping and accessibility primitives live in
[`instrument-kit/`](../app/src/instrument-kit/). The kit holds parts that
figures compose, not finished figures; its
[README](../app/src/instrument-kit/README.md) lists them and the rules for
adding one. The proof route alone loads its headline-theorem ledger JSON.
Teaching instruments live beside their book (for example
[`periodic/instruments/`](../app/src/content/geometry/periodic/instruments/))
and keep their experiment state separate from the Workbench.

In a figure, computed values, tables, coordinates and dynamic readouts come
from Lean. Their definitions belong in `Tessella.Exact` (for *Numbers on the
Line*, [`NumberLine.lean`](../proofs/Tessella/Exact/NumberLine.lean)). An
emitter ([`EmitNumberLine.lean`](../proofs/Tools/EmitNumberLine.lean)) writes
one JSON file per figure under the ignored `generated/figure-data/` directory.
Run `npm run build:figures` to generate and fingerprint these artifacts. Each
typed loader (for example
[`common-step/data.ts`](../app/src/content/number-theory/numbers-on-the-line/instruments/common-step/data.ts))
imports only its own table, so it loads with that lazy figure. TypeScript owns
controls, interpolation and rendering. Static display text that restates a
proved result is exempt.

Generated output belongs in Git only when it is itself source required by a
clean build or an intentionally tracked asset. For example, Lean-generated
symmetry witnesses are imported as proof source and checked by the kernel;
brand marks and icons remain tracked assets. Browser and runtime build outputs
are ignored and fingerprinted, then published by CI for clones to fetch with
`npm run ensure:lean-artifacts`. Never hand-edit generated build artifacts:
when one is stale, run its generator or fetch a bundle for the current inputs.

Chapter prose uses `$...$` for inline mathematics, `[@REFERENCE_ID]` for
citations, and `[[book/chapter|optional label]]` for chapter links. Citation
IDs come from the shared bibliography in
[`content/references.ts`](../app/src/content/references.ts) and must appear in
the chapter's `sources`; links resolve against the catalog's book and chapter
keys. KaTeX renders mathematics at build time as HTML plus MathML, with no
KaTeX runtime JavaScript.

## Source layout

Everything lives under `app/src/`. Dependencies point downward only;
[`architecture.native.test.ts`](../app/src/test/architecture.native.test.ts)
enforces it.

| Folder | Role |
| --- | --- |
| `gpu/`, `lean/`, `ui/` | Bottom layers: shared WebGPU device, canvas lifecycle, render attachments, frame uniforms, orbit camera and pass timestamps; Lean/Wasm bridge; design-system components. |
| `tilings/generate → scene → draw → viewer` | Generators and registry; scene state, colour, motion and permalinks; Canvas, SVG, WebGL2 and WebGPU drawing; the interactive canvas. |
| `instrument-kit/` | Shared parts for teaching instruments, listed in its [README](../app/src/instrument-kit/README.md). |
| `content/` | The Series → Book → Part → Chapter data and MSC taxonomy. |
| `catalog/` | Lookups, numbering and URL builders over `content/`. |
| `site/` | Header, theme, scroll and PWA shell. |
| `reader/`, `workbench/`, `proof/` | Pages: reading books and hosting instruments, the Tiling Workbench, the proof browser and Lean source. |

The shared WebGPU canvas surface pairs the single-sample canvas texture with
a single-sample depth texture.

The 600-cell section instrument is lazy-loaded from its E8 book route. Its
renderer consumes the verified vertex and simplex payload; exact
`ℤ[φ]` coefficient signs determine the combinatorics at the four named
orientations. Section interpolation, camera transforms and rasterization use
floating point. The displayed counts are computed from the exact signs and
topology, while Euler checks are runtime regressions rather than formal proofs
of each section.

The Worker and scripts may import only `lean/`, `tilings/generate`,
`tilings/scene` and `tilings/draw/svg`.

The shared `Foundations, Logic & Verification` series holds chapters that apply across
mathematical subjects; its book slug is `proof-and-verification`. New subject
series can link to these chapters without making proof material part of
tilings-specific navigation.

The router's [scroll manager](../app/src/site/scroll.ts) keeps a
position per history entry. `history.state` holds only the entry key; the
positions are kept in `sessionStorage` (at most 100), so reloads and
Back/Forward restore them. It waits for lazy route content before restoring
or landing at an anchor; changing permalink settings in place doesn't reset
scroll. Lean citations use Back when the preceding entry matches the return
destination and otherwise link to an anchored chapter or proofs entry.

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

The [native entry points](../proofs/Tessella/Native/Entry.lean) export P1, P2, P3,
Ammann–Beenker and all eleven periodic tilings through a [C bridge](../native/bridge.c). The
[WebAssembly build](../scripts/build-lean-wasm.mjs) compiles Lean-generated C,
the required runtime and the bridge into `generated/lean-native/tessella-core.wasm`.
Vite emits a hashed Wasm asset for browser loading; the Cloudflare Worker
imports the original generated module. The [loader](../app/src/lean/core.ts)
initializes the runtime and copies each result out of WebAssembly memory.

The [generator boundary](../app/src/tilings/generate/boundary.ts)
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

[`diagnostics/penrose-compute.ts`](../app/src/tilings/draw/gpu/diagnostics/penrose-compute.ts)
is benchmark-only; within the app only
[`diagnostics/benchmark.ts`](../app/src/tilings/draw/gpu/diagnostics/benchmark.ts)
imports it. Product use requires patch-equivalence verification.

The production service worker uses Workbox precaching for offline operation,
including the hashed Wasm and shader chunks. A waiting update is activated
only after confirmation; all open Tessella tabs then reload. Offline startup
requires an earlier successful online installation.

[Inspection](API.md#inspection) and geometry tests check bounded samples of
native output. These tests are regression checks, not proofs of global coverage
or floating-point equivalence.

See [development](DEVELOPMENT.md) for setup and testing and
[performance](PERFORMANCE.md) for measurement guidance. [Cockpit](COCKPIT.md) is
a separate proposal for a research harness around these commands, and describes
nothing that is built.
