#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/../proofs"
echo "Warming the Lean workspace cache..."
exec "$HOME/.elan/bin/lake" env lean --version
