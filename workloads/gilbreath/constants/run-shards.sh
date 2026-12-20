#!/usr/bin/env bash
# Resumable sharded exact run: run-shards.sh <gilx> <depth> <splitLevel> <ntask> <jobs> <outdir>
# Finished shards are skipped only when the output directory belongs to this run.
# A failed shard keeps its stderr in <outdir>/shard-<task>.err. Sum with sumq.
set -euo pipefail

fail() { printf 'run-shards: %s\n' "$*" >&2; exit 1; }
gilx=$1 depth=$2 split=$3 ntask=$4 jobs=$5 out=$6
gilx=$(command -v -- "$gilx") || fail "could not find the shard executable"
[[ -f "$gilx" && -x "$gilx" ]] || fail "not an executable file: $gilx"
digest=$(sha256sum < "$gilx")
config=$(printf 'format=1\nexecutable_sha256=%s\ndepth=%s\nsplit=%s\nntask=%s\nsym=1\nforce_mpz=%s\n' \
  "${digest%% *}" "$depth" "$split" "$ntask" "${FORCE_MPZ+x}")

mkdir -p "$out"
exec {run_lock}<"$out"
flock -n "$run_lock" || fail "output directory is already in use: $out"
manifest="$out/.run-config"
if [[ -f "$manifest" ]]; then
  printf '%s\n' "$config" | cmp -s - "$manifest" ||
    fail "run configuration differs in $out; choose a fresh output directory"
else
  shopt -s nullglob
  existing=("$out"/shard-*.out)
  (( ${#existing[@]} == 0 )) ||
    fail "untracked shard outputs in $out; choose a fresh output directory"
  printf '%s\n' "$config" > "$manifest.tmp"
  mv "$manifest.tmp" "$manifest"
fi

seq 0 $((ntask - 1)) | xargs -P "$jobs" -I{} bash -c '
  f="$0/shard-$(printf %05d {}).out"
  if [ -s "$f" ] && grep -q "^c = " "$f"; then exit 0; fi
  if SYM=1 "$1" "$2" "$3" {} "$4" > "$f.tmp" 2> "${f%.out}.err"; then
    mv "$f.tmp" "$f"; rm -f "${f%.out}.err"
  else
    echo "shard {} failed: $(head -c 200 "${f%.out}.err")" >&2; exit 1
  fi
' "$out" "$gilx" "$depth" "$split" "$ntask"
