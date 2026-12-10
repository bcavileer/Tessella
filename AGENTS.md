# Agent guidance

- Keep tile generation separate from drawing. Preserve valid tilings and avoid
  abrupt wholesale P2/P3 pattern changes during navigation.
- Keep state, transforms and appearance consistent across Canvas, GPU,
  permalinks, SVG and applicable Worker/export paths. Grout reveals background;
  grid overlays original edges at screen-constant width. P1 polygons can be
  concave.
- P2/P3 interactive geometry is CPU-generated in a Worker; GPU fills use Canvas
  grid composition, with Canvas fallback. GPU subdivision and GPU-only grids are
  experimental.
- The Lean project is in `proofs/`. From the repository root, use
  `lake -d proofs build`, or use the existing Lean VS Code tasks. Run other Lake
  commands from `proofs/` or pass `-d proofs`.

See [architecture](docs/ARCHITECTURE.md) and [development](docs/DEVELOPMENT.md).
