#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
export PATH="$ELAN_HOME/bin:$PATH"

cd "$repo_root/proofs"
echo "Warming the Lean workspace cache..."
exec "$ELAN_HOME/bin/lake" env lean --version
