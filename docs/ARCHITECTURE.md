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

[Inspection](API.md#inspection) and geometry tests check bounded samples. The isolated
[Lean project](../proofs/README.md) models exact geometry separately from the
floating-point application.

See [development](DEVELOPMENT.md) for setup and testing and
[performance](PERFORMANCE.md) for measurement guidance.
