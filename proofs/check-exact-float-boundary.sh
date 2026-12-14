#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

lake build TessellaExact
lake env lean --run check-exact-float-boundary.lean
