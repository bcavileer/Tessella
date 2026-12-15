# Agent guidance

- Keep generation separate from drawing.
- Keep state, transforms and appearance consistent across Canvas, GPU,
  permalinks, SVG and applicable Worker/export paths.
- The Lean project is in `proofs/`. From the repository root, use
  `lake -d proofs build`; run other Lake commands from `proofs/` or pass
  `-d proofs`.
- When asked what is next, check explicit priority decisions and current
  implementation/proof status. Do not infer priority from roadmap order or
  prototype maturity; if none is recorded, say so and label recommendations
  as your own.

See [architecture](docs/ARCHITECTURE.md) and [development](docs/DEVELOPMENT.md).

## Test and verification workflow

Keep the feedback loop targeted and fail fast:

1. During active edits, run only the specific test file or case:
   - `npm test -- --bail=1 path/to/file.test.ts`
   - `npm test -- --bail=1 path/to/file.test.ts -t "test name"`
2. If a test fails, fix it and rerun only that failure:
   - `npm test -- --bail=1 path/to/file.test.ts -t "test name"`
   - `npm test -- --lastFailed --bail=1`
3. Whenever running more than one test file, pass `--bail=1`.
4. For ordinary client/geometry changes, use `npm test -- --bail=1` as the
   normal local verification ceiling. `npm run test:fast` runs the explicit
   pure-logic subset. The optional Vitest changed-dependency filter is
   `npm test -- --changed --bail=1`; it does not select independent E2E or
   Lean checks, so run the matching E2E command directly when needed. Run
   `npm run check` once at the end when TypeScript changes require it.
5. Reserve `npm run test:all` for shared-core, cross-cutting infrastructure,
   or release-level changes, and run it only once at the end. It performs the
   full local verification pipeline and requires the Lean and Playwright
   toolchains. CI intentionally keeps its verification steps separate.

The `test:fast` file list is explicit. Add a new pure test file to
`vitest.fast.config.ts` deliberately; native/Wasm or filesystem-backed tests
belong in the full Vitest suite, not the fast tier. `test:all` excludes the
specialized `npm run native:leaks` check and non-asserting benchmarks.
