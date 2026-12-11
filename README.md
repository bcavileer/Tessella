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
PWA. On phones, tap **Controls** to open the pattern and appearance drawer.
Scroll over the canvas to zoom, or use Ctrl+wheel.

## Provably correct generators

Behind every picture is a generator that computes where each tile goes. A
pattern can look right while hiding tiny cracks, overlaps or incomplete tiles at
some zoom level nobody checked, and ordinary tests only verify the samples you
thought to try.

Tessella's goal is to remove that doubt by making the generators provably
correct. We write exact generators in [Lean](https://lean-lang.org/) and prove
that their tiles cover the region, never overlap and join into complete shapes
at every level of detail — then compile that same Lean code to WebAssembly so
the browser runs what was proved rather than a separate hand-written copy.

This work is in progress: the central proofs for Penrose **P2** (kites & darts)
and partial proofs for **3.4.6.4** are in place, and both exact generators
compile to WebAssembly, while the live browser renderer still defaults to the
TypeScript generators. We are building this in the open to the standards of the
Lean mathematics community, welcoming guidance and aiming to contribute
general-purpose parts upstream. See [proofs/README.md](proofs/README.md) for
what is proved, what is not, and benchmarks.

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
- [Performance](docs/PERFORMANCE.md) — captures and benchmarking.
- [Ideas](docs/IDEAS.md) — possible future directions.
- [Lean proofs and exact generators](proofs/README.md) — proved theorems, limitations, WebAssembly builds and benchmarks.
