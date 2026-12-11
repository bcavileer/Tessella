#!/usr/bin/env bash
set -euo pipefail

elan_installer="$(mktemp)"
trap 'rm -f "$elan_installer"' EXIT

curl --fail --location --silent --show-error https://astral.sh/uv/install.sh | sh
"$HOME/.local/bin/uvx" lean-lsp-mcp --version

curl --fail --location --silent --show-error \
  https://elan.lean-lang.org/elan-init.sh \
  --output "$elan_installer"
sh "$elan_installer" -y --default-toolchain leanprover/lean4:v4.36.0
"$HOME/.elan/bin/lean" --version
export PATH="$HOME/.elan/bin:$PATH"

cd proofs
sh get-mathlib-cache.sh
"$HOME/.elan/bin/lake" build
cd ..
cd proofs-wasm
"$HOME/.elan/bin/lake" build TessellaWasmResources
cd ..
node scripts/ensure-lean-assets.mjs
