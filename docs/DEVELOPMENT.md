# Development

Use Node.js 26 (as in CI). Node.js 22.12+ within the Node 22 release line,
Node.js 24 and Node.js 26 or newer are also supported.

```bash
npm install
npm run dev          # Vite on :5000
npm run check        # TypeScript
npm test             # Vitest
npm run build        # static production build
```

For browser and Worker tests, install Chromium and its dependencies first:

```bash
npx playwright install --with-deps chromium
npm run test:e2e
npm run test:worker
npm run test:gpu-grid
npm run test:gpu-parity
```

To reuse a running Vite server, set
`E2E_BASE_URL=http://localhost:5000/` for the browser suite.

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
`npm run deploy:worker`; both commands ensure generated Lean VIR assets first.

VS Code tasks cover TypeScript, unit and browser tests, GPU checks, Worker
tests, production builds and Lean verification. The `Lean: Ensure WASM Assets`
task writes disposable Lean VIR assets under `generated/lean-vir`; they are
gitignored build artifacts and are not committed. The Playwright MCP server is
intended for interactive browser inspection, while the scripted `e2e/` checks
remain the repeatable CI path. Context7 supplies current library documentation;
Lean LSP handles goals, diagnostics, tactics and theorem verification.

## Adding a tiling

Create a `TilingEntry` with a pure `(bounds, tileSize, params) → Tile[] |
Promise<Tile[]>` generator and register it in
[`client/src/lib/tilings/index.ts`](../client/src/lib/tilings/index.ts).
Add geometry tests and check the relevant controls, rendering and export paths.

## Deployment

CI tests and deploys the static site to GitHub Pages on pushes to `main`.
The Cloudflare Worker is deployed separately. For a sub-path build:

```bash
BASE_PATH=/Tessella/ npm run build  # output in dist/public
```
