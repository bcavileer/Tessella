# Tessella

An interactive app for exploring mathematical tilings — patterns of shapes that
cover a flat surface with no gaps and no overlaps, from familiar square and
honeycomb grids to aperiodic Penrose tilings that fill the plane without ever
repeating.

![Tessella showing a Penrose P3 tiling](.github/images/screenshot.webp)

## Tilings

| Category | Patterns |
|---|---|
| Regular | Square `4.4.4.4` · Triangular `3.3.3.3.3.3` · Hexagonal `6.6.6` |
| Semi-regular | Truncated Square `4.8.8` · Trihexagonal `3.6.3.6` · Elongated Triangular `3.3.3.4.4` · Rhombitrihexagonal `3.4.6.4` · Snub Hexagonal `3.3.3.3.6` · Truncated Hexagonal `3.12.12` · Snub Square `3.3.4.3.4` |
| Aperiodic | Penrose **P1** (pentagons/boats/stars), **P2** (kites & darts), **P3** (rhombi) · Ammann–Beenker (octagonal) |

## Explore

Pan, zoom and rotate; choose patterns and palettes; animate rotation and color;
and export PNG, JPG or SVG stills or share a link. The app is an installable
PWA. On phones, tap **Controls** for pattern settings and **More actions** for
appearance, information and diagnostics.
Scroll over the canvas to zoom, or use Ctrl+wheel.
Use **Appearance** in the header or its action menu to follow the system theme
or choose light or dark; this preference is saved locally and
does not change the tiling or its exported colors.
**About** explains the selected pattern. The project's
[mathematical background](docs/LEARNING.md) is available in the repository.

## Exact and verified geometry generators

Behind every picture is a generator that computes where each tile goes. A
pattern can look right while hiding tiny cracks, overlaps or incomplete tiles at
some zoom level nobody checked, and ordinary tests only verify the samples you
thought to try.

Tessella implements its tiling generators in [Lean](https://lean-lang.org/)
and compiles them to WebAssembly. The browser, Worker and inspection tools use
that shared generator core; tile generation is separate from rendering.
Formal proofs cover specific exact models and native correspondences, while
floating-point pruning, output conversion and whole-patch coverage remain
partly tested rather than fully proved. See [proofs/README.md](proofs/README.md)
for the precise proof boundaries and current benchmark method.

Even Tessella's platform mark is built from mathematics: Lean checks an exact
icosahedron and three perpendicular golden rectangles, then generates the
light and dark SVGs. CI checks the generated assets for drift. Explore the
[mark and its construction](docs/BRAND.md#the-exact-mark).

## Run locally

Use Node.js 26 (as in CI); Node.js 22.12+ within the Node 22 release line,
Node.js 24 and Node.js 26 or newer are also supported.

```bash
npm install
npm run dev    # Vite on :5000
npm run check  # TypeScript
npm test       # Vitest
```

See the [development guide](docs/DEVELOPMENT.md) for browser and Worker tests,
the dev container, contribution guidance and deployment.

## Documentation

- [Development](docs/DEVELOPMENT.md) — setup, tests, containers and deployment.
- [Wallpaper and inspection API](docs/API.md) — local Worker usage.
- [Architecture](docs/ARCHITECTURE.md) — geometry, rendering, state and tests.
- [Brand direction](docs/BRAND.md) — Tessella platform identity and logo concept.
- [Performance](docs/PERFORMANCE.md) — captures and benchmarking.
- [Roadmap](docs/ROADMAP.md) — prioritized next steps and proof boundaries.
- [Research notes](docs/RESEARCH.md) — unverified ideas, open problems and research leads.
- [Lean proofs and exact generators](proofs/README.md) — proved theorems, limitations, WebAssembly builds and benchmarks.
