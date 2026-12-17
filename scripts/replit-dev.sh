#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root"

export ELAN_HOME="${ELAN_HOME:-$repo_root/.cache/lean-home/.elan}"
export PATH="$ELAN_HOME/bin:$PATH"

LEAN_SETUP_MODE=toolchain bash .devcontainer/setup-lean.sh
exec npm run dev -- --host 0.0.0.0 --strictPort
