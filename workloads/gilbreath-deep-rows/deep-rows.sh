#!/usr/bin/env bash
set -Eeuo pipefail

script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
usage() {
  echo "Usage: $0 run {pilot|full|tiny} shard_id" >&2
  exit 2
}

[[ $# -eq 3 && $1 == run ]] || usage
stage=$2
shard_id=$3
[[ "$shard_id" =~ ^[0-9]+$ ]] || usage
[[ "$shard_id" == 0 ]] || {
  echo "deep-row scan is a single-job workload; shard_id must be 0" >&2
  exit 2
}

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
  tiny)
    args=(1000000 16 16384 1000 10000 100000 1000000)
    ;;
  *)
    usage
    ;;
esac

: "${S3_BASE:?S3_BASE must be set by the shard worker}"
: "${OMP_NUM_THREADS:=4}"
[[ "$OMP_NUM_THREADS" =~ ^[1-9][0-9]*$ ]] || {
  echo "OMP_NUM_THREADS must be a positive integer" >&2
  exit 2
}

work_dir=$(mktemp -d)
trap 'rm -rf "$work_dir"' EXIT
source_file="$work_dir/blocks.c"
binary="$work_dir/blocks"
source_uri="${S3_BASE%/}/inputs/blocks.c"
source_sha=0777096f003b14588515f8f02a136995144f374dd136df4bdfdf579c46373931

aws s3 cp "$source_uri" "$source_file" --only-show-errors
if ! printf '%s  %s\n' "$source_sha" "$source_file" | sha256sum --check --status; then
  echo "blocks.c checksum does not match the runbook-pinned source" >&2
  exit 2
fi

gcc -O3 -march=native -fopenmp "$source_file" -o "$binary" -lm
export OMP_NUM_THREADS
printf 'deep-rows: stage=%s threads=%s source_sha256=%s\n' \
  "$stage" "$OMP_NUM_THREADS" "$source_sha" >&2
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
nice -n 10 "$binary" "${args[@]}"
