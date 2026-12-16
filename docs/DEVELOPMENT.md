# Development

Use Node.js 26 (as in CI). Node.js 22.12+ within the Node 22 release line,
Node.js 24 and Node.js 26 or newer are also supported.

```bash
npm install
npm run build:lean-source # generate the in-site, highlighted Lean sources
npm run build:wasm   # required by native/Wasm tests when run directly
npm run build:wgsl   # required by generated periodic WGSL tests when run directly
npm run build:logo   # regenerate the Lean mark and site icons (see BRAND.md)
npm run dev          # Vite on :5000
npm run check        # TypeScript
npm run test:unit    # pure, no-I/O *.test.ts Vitest project
npm run test:component # *.test.tsx React component tests (happy-dom + Testing Library)
npm run test:native  # *.native.test.ts Lean Wasm & filesystem Vitest project
npm test -- --bail=1 # complete Vitest suite (unit + component + native)
npm test -- --changed --bail=1 # Vitest tests affected by changed files
npm run test:e2e     # feature-organized Playwright UI tests (e2e/specs/)
npm run test:e2e:runtime # browser renderer fallback & cell-limit tests (e2e/runtime/)
npm run test:e2e:gpu # Playwright WebGPU/WebGL2 parity, E8, Penrose, and WGSL specs (e2e/gpu/)
npm run test:all     # full local verification; reserve for cross-cutting/release changes
npm run build        # static production build
```

`npm run test:all` runs typecheck, Lean proofs and headline-axiom checks,
WGSL/Wasm generation, native audit and smoke checks, all Vitest projects,
Playwright `ui` / `runtime` / `gpu` projects, PWA and Worker harnesses, and the
production build. It is a local convenience; CI keeps these checks as separate
steps for clear failure reporting and artifact handling. It requires the Lean
toolchain and Playwright Chromium and excludes the specialized `native:leaks`
profile and performance benchmarks.

Lean source pages are generated with SubVerso by `npm run build:lean-source`.
The published module manifest is
[`lean-source-modules.json`](../app/src/proof/lean-source-modules.json); only
listed modules are exported. Generated JSON under `app/public/lean-source/`
is ignored by Git and fingerprinted with the source inputs. Run the command
after changing Lean sources or the manifest before starting the dev server or
building locally. CI caches the verified data and passes it to the Pages build,
which does not need the Lean toolchain.

The generated Wasm core and WGSL are gitignored, so each build also writes a
fingerprint (`generated/lean-native/tessella-core.fingerprint`,
`generated/lean-wgsl/lean-wgsl.fingerprint`) of its input files and outputs.
[`require-lean-artifacts.mjs`](../scripts/require-lean-artifacts.mjs) recomputes
it: `npm run build` and `npm run deploy:worker` fail when an artifact is missing,
was changed after its build, or is older than its inputs (`proofs/Tessella/Exact`,
`proofs/Tessella/Native`, the Lake toolchain files, the respective build scripts,
and for Wasm the bridge, shims and pinned Binaryen identity; for WGSL also
`proofs/Tools/EmitWgsl.lean`). The native Vitest suites fail on a stale core, and
`npm run dev` only warns. Rebuild with
`npm run build:wasm` or `npm run build:wgsl`; the inputs are listed in
[`artifact-fingerprint.mjs`](../scripts/artifact-fingerprint.mjs).

Vitest supports path and case targeting, for example:

```bash
npm test -- --bail=1 app/src/tilings/scene/__tests__/permalink.test.ts
npm test -- --bail=1 app/src/tilings/scene/__tests__/permalink.test.ts -t "round-trips"
npm test -- --lastFailed --bail=1
```

The changed-file filter is Vitest-only; it does not infer dependencies for
separate E2E or Lean commands. Run the matching E2E script directly for those
changes.

For browser and Worker tests, install Chromium and its dependencies first:

```bash
npx playwright install --with-deps chromium
npm run test:e2e
npm run test:e2e:runtime
npm run test:e2e:gpu
npm run test:e2e:wgsl
npm run test:pwa
npm run test:worker
```

Playwright defines three named projects in `playwright.config.ts`: `ui`
(`e2e/specs/`), `runtime` (`e2e/runtime/`), and `gpu` (`e2e/gpu/`). Filter
individual specs or tags with `-g`/`--grep` (for example `--grep @smoke` or
`--grep @book`). All three projects share the Playwright Vite server
configuration and reuse `E2E_BASE_URL` when set. Multi-build PWA offline/update
checks and local Wrangler Worker API checks stay in dedicated Node harnesses
under `e2e/harnesses/`.

The Canvas/WebGL2 parity harness compares tile fills and transforms in the Workbench,
and measures grid strokes separately with the same geometry in both renderers.
The fill comparison checks both whole-frame mean error and flat interior pixels;
Canvas and WebGL2 need not antialias tile boundaries identically.

The [development container](../.devcontainer/devcontainer.json) installs the
project dependencies, Chromium and the [Lean proof project](../proofs/README.md).
Its Lean setup also resolves and builds the pinned Lean VIR resource pack.
On each container start, including resumes,
[`warm-lean.sh`](../.devcontainer/warm-lean.sh) loads the Lake workspace with
`lake env lean --version` from `proofs/`. The container's `waitFor` setting waits
for this startup step to finish. This warms filesystem caches to reduce cold
Lean MCP initialization delays; it does not verify MCP connectivity or change
its initialization timeout. Warm-up errors fail the startup command explicitly.

The Lean project is in `proofs/`, not the repository root. To build it from the
repository root, run `lake -d proofs build`, or use the `Lean: Build` VS Code
task. See the [Lean project documentation](../proofs/README.md) for other targets.

Run `npm run dev:worker` for the separate Worker. Deploy it with
`npm run deploy:worker`; both use the same generated Lean/WebAssembly core.

VS Code tasks cover TypeScript, unit and browser tests, GPU checks, Worker
tests, production builds and Lean verification. The Lean VIR resource-pack task
is used by Lean tooling; the runtime geometry artifact is
`generated/lean-native/tessella-core.wasm`, produced by `npm run build:wasm`.
Both are ignored build artifacts. The Playwright MCP server is intended for
interactive browser inspection, while the scripted `e2e/` checks remain the
repeatable CI path. Lean LSP handles goals, diagnostics, tactics and theorem
verification.

## Adding a tiling

Add the generator to the Lean exact/native API and its flat-record boundary,
then add pattern metadata and controls to
[`app/src/tilings/generate/registry.ts`](../app/src/tilings/generate/registry.ts).
Add native-output geometry tests and check controls, rendering and export paths.

## Deployment

CI tests and deploys the static site to GitHub Pages on pushes to `main`.
The Cloudflare Worker is deployed separately. For a sub-path build:

```bash
BASE_PATH=/Tessella/ npm run build  # output in dist/public
```
