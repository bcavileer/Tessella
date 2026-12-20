#!/usr/bin/env bash
# Resumable sharded exact run: run-shards.sh <gilx> <depth> <splitLevel> <ntask> <jobs> <outdir>
# Each task writes <outdir>/shard-<task>.out; finished shards (with a "c = " line) are skipped,
# so the script can be rerun after an interruption. A shard that fails keeps its stderr in
# <outdir>/shard-<task>.err and makes the script exit non-zero at the end. Sum with sumq.
set -euo pipefail
gilx=$1 depth=$2 split=$3 ntask=$4 jobs=$5 out=$6
mkdir -p "$out"
seq 0 $((ntask - 1)) | xargs -P "$jobs" -I{} bash -c '
  f="$0/shard-$(printf %05d {}).out"
  if [ -s "$f" ] && grep -q "^c = " "$f"; then exit 0; fi
  if SYM=1 "$1" "$2" "$3" {} "$4" > "$f.tmp" 2> "${f%.out}.err"; then
    mv "$f.tmp" "$f"; rm -f "${f%.out}.err"
  else
    echo "shard {} failed: $(head -c 200 "${f%.out}.err")" >&2; exit 1
  fi
' "$out" "$gilx" "$depth" "$split" "$ntask"
