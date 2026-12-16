# Running Tessella on Replit

The Replit preview runs the React/Vite site from the repository root with:

```bash
npm run dev
```

Vite listens on `0.0.0.0:5000`, which is the port used by the Replit web preview.
The configured **Start application** workflow runs this command automatically.

This repository does not commit its generated Lean/Wasm and WGSL assets. The
first setup needs the pinned Lean toolchain and these generated runtime assets.
Keep the toolchain in the workspace cache, not the smaller container home:

```bash
mkdir -p .cache/lean-home
HOME="$PWD/.cache/lean-home" CI=1 bash .devcontainer/setup-lean.sh
HOME="$PWD/.cache/lean-home" PATH="$PWD/.cache/lean-home/.elan/bin:$PATH" npm run build:wasm
HOME="$PWD/.cache/lean-home" PATH="$PWD/.cache/lean-home/.elan/bin:$PATH" npm run build:wgsl
```

Then restart **Start application**. To generate the searchable Lean source pages
as well, run `npm run build:lean-source` with the same `HOME` and `PATH`
prefixes. The separate Cloudflare Worker is optional for the site preview and
can be started with `npm run dev:worker`.
