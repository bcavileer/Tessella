#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root"

export ELAN_HOME="${ELAN_HOME:-$repo_root/.cache/lean-home/.elan}"
export PATH="$ELAN_HOME/bin:$PATH"

if ! TESSELLA_ARTIFACT_FETCH_ONLY=1 npm run ensure:lean-artifacts; then
  echo "[replit] Runtime artifact bundles are missing; installing the Lean toolchain."
  LEAN_SETUP_MODE=toolchain bash .devcontainer/setup-lean.sh
  npm run ensure:lean-artifacts
fi

if ! TESSELLA_ARTIFACT_FETCH_ONLY=1 npm run ensure:lean-artifacts -- --source; then
  echo "[replit] Published proof-source pages are unavailable; continuing without them."
fi

exec npm run dev -- --host 0.0.0.0 --strictPort
