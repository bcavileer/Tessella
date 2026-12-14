#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

fixture=$(mktemp -d)
trap 'rm -r -- "$fixture"' EXIT
cp check-exact-float-boundary.lean check-exact-float-boundary.sh lean-toolchain "$fixture"
cd -- "$fixture"
mkdir -p TessellaExact/Nested

cat > lakefile.lean <<'EOF'
import Lake
open Lake DSL
package boundaryFixture
lean_lib TessellaExact where
  globs := #[.andSubmodules `TessellaExact]
lean_lib TessellaNative
lean_lib Helpers
EOF

expect_failure() {
  local label=$1 expected output
  shift
  if output=$(bash check-exact-float-boundary.sh 2>&1); then
    printf 'Expected failure for %s:\n%s\n' "$label" "$output" >&2
    exit 1
  fi
  for expected in "$@"; do
    if [[ "$output" != *"$expected"* ]]; then
      printf 'Unexpected failure for %s:\n%s\n' "$label" "$output" >&2
      exit 1
    fi
  done
  printf 'Rejected %s\n' "$label"
}

printf 'def root : Nat := 1\n' > TessellaExact.lean
printf 'private def orphan : Nat := 2\n' > TessellaExact/Nested/Orphan.lean
bash check-exact-float-boundary.sh

printf 'def notBuilt : Nat := 3\n' > TessellaExact/Nested/NotBuilt.lean
if output=$(lake env lean --run check-exact-float-boundary.lean 2>&1) ||
    [[ "$output" != *NotBuilt.olean* ]]; then
  printf 'Expected a missing-object failure:\n%s\n' "$output" >&2
  exit 1
fi
printf 'Rejected an Exact module whose object file was missing\n'
rm -- TessellaExact/Nested/NotBuilt.lean

for type in Float Float32 FloatArray; do
  printf 'def explicit : Option %s := none\n' "$type" > TessellaExact.lean
  expect_failure "explicit $type in the root module" "explicit -> $type ("
done

printf 'def inferred := 0.5\n' > TessellaExact.lean
expect_failure 'inferred Float' 'inferred ->' '-> Float'

printf 'def root : Nat := 1\n' > TessellaExact.lean
cat > TessellaExact/Nested/Orphan.lean <<'EOF'
module
private def orphan : Float := 0.0
EOF
expect_failure 'private Float in an unimported nested module' 'orphan ->' '-> Float'
printf 'private def orphan : Nat := 2\n' > TessellaExact/Nested/Orphan.lean

cat > Helpers.lean <<'EOF'
module
private def leaf (n : Nat) : Nat := (Float.ofNat n).toUInt64.toNat
private def middle (n : Nat) : Nat := leaf n
public def outer (n : Nat) : Nat := middle n
EOF
printf 'import Helpers\ndef fromOtherModule (n : Nat) := outer n\n' > TessellaExact.lean
expect_failure 'multi-hop Float dependency through private definitions' 'fromOtherModule -> outer' \
  'middle ->' 'leaf ->' '-> Float'

cat > Helpers.lean <<'EOF'
structure Box where
  width : Float
EOF
printf 'import Helpers\ndef ignoresBox (_ : Box) : Nat := 0\n' > TessellaExact.lean
expect_failure 'foreign structure with a Float field' 'ignoresBox -> Box -> Box.mk' '-> Float'
rm -- Helpers.lean

printf 'def nativeRoot : Nat := 0\n' > TessellaNative.lean
printf 'import TessellaNative\ndef root : Nat := 1\n' > TessellaExact.lean
expect_failure 'import of the bare Native module' 'exact import graph contains TessellaNative'

printf 'def root : Nat := 1\n' > TessellaExact.lean
printf 'def broken : Nat := "not a natural number"\n' > TessellaExact/Nested/Orphan.lean
expect_failure 'unimported nested module that cannot build' 'Orphan.lean:'
