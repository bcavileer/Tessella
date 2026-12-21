#!/usr/bin/env bash
set -Eeuo pipefail

usage() {
  echo "Usage: $0 run {pilot|full|e12|tiny} shard_id shard_count" >&2
  exit 2
}

[[ $# -eq 4 && $1 == run ]] || usage
stage=$2
shard_id=$3
shard_count=$4
[[ "$shard_id" =~ ^[0-9]+$ ]] || usage
[[ "$shard_count" =~ ^[1-9][0-9]*$ ]] || usage
(( 10#$shard_id < 10#$shard_count )) || usage

case "$stage" in
  pilot)
    args=(4000000000 2048 16384 1000000000 2000000000 4000000000)
    ;;
  full)
    args=(
      100000000000 4096 16384
      10000000 31622777 100000000 316227766
      1000000000 2000000000 3162277660 10000000000
      31622776602 100000000000
    )
    ;;
  e12)
    args=(
      1000000000000 4096 16384
      10000000 31622777 100000000 316227766
      1000000000 2000000000 3162277660 10000000000
      31622776602 100000000000 316227766017 1000000000000
    )
    ;;
  tiny)
    args=(1000000 16 16384 1000 10000 100000 1000000)
    ;;
  *)
    usage
    ;;
esac

: "${OMP_NUM_THREADS:=4}"
[[ "$OMP_NUM_THREADS" =~ ^[1-9][0-9]*$ ]] || {
  echo "OMP_NUM_THREADS must be a positive integer" >&2
  exit 2
}

binary=$(command -v blocks) || {
  echo "blocks executable is missing from the Gilbreath image" >&2
  exit 2
}
export OMP_NUM_THREADS
printf 'deep-rows: stage=%s threads=%s\n' "$stage" "$OMP_NUM_THREADS" >&2
grep -m1 'model name' /proc/cpuinfo >&2 || true
if [[ -r /sys/fs/cgroup/memory.max ]]; then
  printf 'deep-rows: memory_limit_bytes=' >&2
  cat /sys/fs/cgroup/memory.max >&2
elif [[ -r /sys/fs/cgroup/memory/memory.limit_in_bytes ]]; then
  printf 'deep-rows: memory_limit_bytes=' >&2
  cat /sys/fs/cgroup/memory/memory.limit_in_bytes >&2
else
  echo "deep-rows: memory limit unavailable" >&2
fi
nice -n 10 "$binary" --shard "$shard_id" "$shard_count" "${args[@]}"
