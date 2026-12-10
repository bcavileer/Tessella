# Tessella

An interactive visualizer for mathematical tilings and tessellations — from the
classic square grid to Penrose-inspired patterns.

![Tessella showing a Penrose P3 tiling](.github/images/screenshot.webp)

## Tilings

| Category | Patterns |
|---|---|
| Regular | Square `4.4.4.4` · Triangular `3.3.3.3.3.3` · Hexagonal `6.6.6` |
| Semi-regular | Truncated Square `4.8.8` · Trihexagonal `3.6.3.6` · Elongated Triangular `3.3.3.4.4` · Rhombitrihexagonal `3.4.6.4` · Snub Hexagonal `3.3.3.3.6` · Truncated Hexagonal `3.12.12` · Snub Square `3.3.4.3.4` |
| Aperiodic | Penrose **P1** (pentagons/boats/stars), **P2** (kites & darts), **P3** (rhombi) · Ammann–Beenker (octagonal) |

Geometry tests check sampled coverage, edge matching and substitution
properties.

## Explore

Pan, zoom and rotate; choose patterns and palettes; animate rotation and color;
and export PNG, JPG or SVG stills or share a link. The app is an installable
PWA. On phones, tap **Controls** to open the pattern and appearance drawer.
Scroll over the canvas to zoom, or use Ctrl+wheel.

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
- [Lean experiments](proofs/README.md) — exact-model proofs and limitations.
