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
Run `npx wrangler dev --local` for the separate Worker.

## Adding a tiling

Create a `TilingEntry` with a pure `(bounds, tileSize, params) → Tile[]`
generator and register it in
[`client/src/lib/tilings/index.ts`](../client/src/lib/tilings/index.ts).
Add geometry tests and check the relevant controls, rendering and export paths.

## Deployment

CI tests and deploys the static site to GitHub Pages on pushes to `main`.
The Cloudflare Worker is deployed separately. For a sub-path build:

```bash
BASE_PATH=/Tessella/ npm run build  # output in dist/public
```
