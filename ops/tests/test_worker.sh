#!/usr/bin/env bash
# Worker behaviour against S3Mock. Needs docker and the aws CLI.
set -Eeuo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
worker="$root/ops/worker.sh"
bucket=tessella-worker-test
# shellcheck source=s3mock.sh
source "$root/ops/tests/s3mock.sh"
s3mock_start "$bucket"
temp=$(mktemp -d)
trap 'rm -rf "$temp"; s3mock_stop' EXIT

base="s3://$bucket/runs/t"
failures=0

fail() {
  echo "not ok: $*" >&2
  failures=$((failures + 1))
}

# run_worker <expected exit> <label> [VAR=value...]
run_worker() {
  local want=$1 label=$2 got=0
  shift 2
  env S3_BASE="$base" RUN_ID=t BUILD_SHA=build-1 \
    SHARD_CMD="printf 'ok %s\n' {shard_id}; echo progress >&2" \
    SHARD_VALIDATE_CMD="grep -qx 'ok [0-9]*' \"\$SHARD_OUT\"" \
    AWS_BATCH_JOB_ARRAY_INDEX=0 AWS_BATCH_JOB_ATTEMPT=1 AWS_BATCH_JOB_ID=job \
    "$@" bash "$worker" >"$temp/$label.log" 2>&1 || got=$?
  if [[ $got == "$want" ]]; then
    echo "ok: $label"
  else
    fail "$label exited $got, expected $want"
    sed 's/^/  | /' "$temp/$label.log" >&2
  fi
}

fetch() {
  aws s3 cp "$1" - --only-show-errors 2>/dev/null
}

exists() {
  aws s3api head-object --bucket "$bucket" --key "${1#s3://"$bucket"/}" >/dev/null 2>&1
}

headers() {
  fetch "$base/shards/shard-00000.log" | grep -c '^# shard=' || true
}

run_worker 0 success
[[ $(fetch "$base/shards/shard-00000.out") == "ok 0" ]] || fail "success output"
fetch "$base/shards/shard-00000.meta.json" | grep -q '"build_sha": "build-1"' \
  || fail "success metadata"
fetch "$base/shards/shard-00000.log" | grep -q '^progress$' || fail "stderr reaches the log"
grep -q '^# shard=0 attempt=1' "$temp/success.log" || fail "header reaches the container log"

run_worker 0 skip
grep -q 'already verified' "$temp/skip.log" || fail "verified shard was recomputed"
[[ $(headers) == 1 ]] || fail "skip appended an attempt header"

run_worker 0 new-build BUILD_SHA=build-2 AWS_BATCH_JOB_ATTEMPT=2
grep -q 'already verified' "$temp/new-build.log" && fail "shard from another build was skipped"
fetch "$base/shards/shard-00000.meta.json" | grep -q '"build_sha": "build-2"' \
  || fail "rerun metadata"
[[ $(headers) == 2 ]] || fail "rerun did not keep the earlier attempt's log"

run_worker 1 command-failure AWS_BATCH_JOB_ARRAY_INDEX=1 SHARD_CMD='echo partial {shard_id}; exit 4'
exists "s3://$bucket/rejected/t/runs/shard-00001.job.attempt-1.out" \
  || fail "failed command's output was not preserved"
exists "$base/shards/shard-00001.out" && fail "failed command published output"

run_worker 1 validator-failure AWS_BATCH_JOB_ARRAY_INDEX=2 SHARD_CMD='echo bad {shard_id}'
exists "s3://$bucket/rejected/t/runs/shard-00002.job.attempt-1.out" \
  || fail "rejected output was not preserved"
exists "$base/shards/shard-00002.out" && fail "rejected output was published"

run_worker 3 config-error SHARD_CMD='echo no placeholder'
run_worker 3 unknown-build BUILD_SHA=unknown
run_worker 2 upload-failure AWS_BATCH_JOB_ARRAY_INDEX=3 FAKE_AWS_FAIL=s3.upload
run_worker 2 list-failure AWS_BATCH_JOB_ARRAY_INDEX=3 FAKE_AWS_FAIL=s3api.list-objects-v2

run_worker 2 interrupted AWS_BATCH_JOB_ARRAY_INDEX=4 SHARD_INTERRUPT_AFTER_SECONDS=1 \
  SHARD_CMD='sleep 5; echo ok {shard_id}'
exists "s3://$bucket/rejected/t/runs/shard-00004.job.attempt-1.out" \
  || fail "interrupted output was not preserved"
run_worker 0 after-interruption AWS_BATCH_JOB_ARRAY_INDEX=4 AWS_BATCH_JOB_ATTEMPT=2 \
  SHARD_INTERRUPT_AFTER_SECONDS=1 SHARD_CMD='sleep 2; echo ok {shard_id}'

printf '7\n5\n' >"$temp/list"
aws s3 cp "$temp/list" "$base/retries/list.txt" --only-show-errors
run_worker 0 shard-list AWS_BATCH_JOB_ARRAY_INDEX=1 SHARD_LIST="$base/retries/list.txt"
[[ $(fetch "$base/shards/shard-00005.out") == "ok 5" ]] || fail "SHARD_LIST picked the wrong shard"
run_worker 3 shard-list-short AWS_BATCH_JOB_ARRAY_INDEX=2 SHARD_LIST="$base/retries/list.txt"

run_worker 0 preflight SHARD_ID=0 S3_BASE="s3://$bucket/preflight/t"
exists "s3://$bucket/preflight/t/shards/shard-00000.out" || fail "preflight output"

if (( failures )); then
  echo "$failures worker checks failed" >&2
  exit 1
fi
echo "worker checks passed"
