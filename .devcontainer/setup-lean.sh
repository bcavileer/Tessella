#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
elan_home="${ELAN_HOME:-$HOME/.elan}"
lean_toolchain="$(tr -d '\r\n' < "$repo_root/proofs/lean-toolchain")"
setup_mode="${LEAN_SETUP_MODE:-full}"
stage="Lean setup initialization"

on_error() {
  local status=$?
  printf 'Lean setup failed during %s (exit code %s).\n' "$stage" "$status" >&2
  exit "$status"
}
trap on_error ERR

case "$setup_mode" in
  full|toolchain|none) ;;
  *)
    echo "LEAN_SETUP_MODE must be 'full', 'toolchain', or 'none' (got '$setup_mode')." >&2
    exit 2
    ;;
esac

if [ "$setup_mode" = none ]; then
  echo "Lean setup skipped (fetch-only mode)."
  exit 0
fi

export ELAN_HOME="$elan_home"
export PATH="$ELAN_HOME/bin:$PATH"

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

# Install Elan only once, and keep its toolchains under ELAN_HOME rather than
# assuming that the user's home directory has enough space.
if [ ! -x "$ELAN_HOME/bin/elan" ]; then
  stage="Elan installation"
  echo "[lean-setup] Installing Elan."
  curl "${curl_retry[@]}" \
    https://elan.lean-lang.org/elan-init.sh \
    --output "$elan_installer"
  retry env ELAN_HOME="$ELAN_HOME" sh "$elan_installer" -y --default-toolchain "$lean_toolchain"
fi

stage="Lean toolchain installation"
echo "[lean-setup] Installing Lean toolchain $lean_toolchain."
retry "$ELAN_HOME/bin/elan" toolchain install "$lean_toolchain"
"$ELAN_HOME/bin/elan" default "$lean_toolchain"
"$ELAN_HOME/bin/lean" --version

if [ "$setup_mode" = "toolchain" ]; then
  echo "Lean toolchain ready at $ELAN_HOME (runtime-only setup; full proof build skipped)."
  exit 0
fi

# lean-lsp-mcp is an editor tool; CI only needs Lean itself.
if [ -z "${CI:-}" ]; then
  stage="Lean editor tooling installation"
  echo "[lean-setup] Installing Lean editor tooling."
  curl "${curl_retry[@]}" https://astral.sh/uv/install.sh --output "$uv_installer"
  retry sh "$uv_installer"
  retry "$HOME/.local/bin/uvx" lean-lsp-mcp --version
fi

cd "$repo_root/proofs"
stage="Mathlib cache download"
echo "[lean-setup] Downloading Mathlib cache."
sh get-mathlib-cache.sh
stage="Lean proof build"
echo "[lean-setup] Building Lean proofs."
"$ELAN_HOME/bin/lake" build
