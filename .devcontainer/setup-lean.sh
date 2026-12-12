#!/usr/bin/env bash
set -euo pipefail

elan_installer="$(mktemp)"
uv_installer="$(mktemp)"
trap 'rm -f "$elan_installer" "$uv_installer"' EXIT

# Retry a command on failure so a brief network hiccup does not fail setup.
retry() {
  local attempt
  for attempt in 1 2 3; do
    "$@" && return 0
    [ "$attempt" -lt 3 ] || break
    echo "Attempt $attempt failed: $*; retrying in $((attempt * 15))s" >&2
    sleep $((attempt * 15))
  done
  return 1
}

curl_retry=(--fail --location --silent --show-error --retry 5 --retry-all-errors --retry-delay 5)

# lean-lsp-mcp is an editor tool; CI only needs Lean itself.
if [ -z "${CI:-}" ]; then
  curl "${curl_retry[@]}" https://astral.sh/uv/install.sh --output "$uv_installer"
  retry sh "$uv_installer"
  retry "$HOME/.local/bin/uvx" lean-lsp-mcp --version
fi

curl "${curl_retry[@]}" \
  https://elan.lean-lang.org/elan-init.sh \
  --output "$elan_installer"
retry sh "$elan_installer" -y --default-toolchain leanprover/lean4:v4.37.0-rc2
"$HOME/.elan/bin/lean" --version
export PATH="$HOME/.elan/bin:$PATH"

cd proofs
sh get-mathlib-cache.sh
"$HOME/.elan/bin/lake" build
cd ..
