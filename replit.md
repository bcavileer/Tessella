# Running Tessella on Replit

The Replit preview runs the React/Vite site from the repository root. The
**Project** workflow runs `npm run dev:replit`, which fetches the runtime
artifact bundles first and prepares Lean only if one is unavailable. It then
tries to fetch optional proof-source pages and starts Vite. Vite listens on
`0.0.0.0:5000`.

The pinned Lean toolchain is stored under `.cache/lean-home/.elan` on the
workspace volume, avoiding the smaller container home. If runtime bundles are
missing, Replit skips the full proof build and installs only the pinned
toolchain; the `build:wasm` and `build:wgsl` scripts build what the preview
requires.

Generated proof-source pages require the full Mathlib setup to build. The
devcontainer ensures them after the full Lean build; Replit can use a published
bundle when available. To generate them manually in Replit,
export the Replit Lean home and add its binaries to `PATH`, then run:

```bash
export ELAN_HOME="$PWD/.cache/lean-home/.elan"
export PATH="$ELAN_HOME/bin:$PATH"
LEAN_SETUP_MODE=full CI=1 bash .devcontainer/setup-lean.sh
npm run ensure:lean-artifacts -- --source
```

The separate Cloudflare Worker is optional for the site preview and can be
started with `npm run dev:worker`.
