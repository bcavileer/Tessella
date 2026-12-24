#!/usr/bin/env bash
# Worker behaviour against S3Mock. Needs docker and the aws CLI.
set -Eeuo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
worker="$root/ops/worker.sh"
real_aws=$(command -v aws)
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
fetch "$base/shards/shard-00000.log" | grep -Eq '^# total=[0-9]+$' || fail "success log has no total"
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
run_worker 2 interrupted AWS_BATCH_JOB_ARRAY_INDEX=4 SHARD_INTERRUPT_AFTER_SECONDS=1 \
  SHARD_CMD='sleep 5; echo ok {shard_id}'
exists "s3://$bucket/rejected/t/runs/shard-00004.job.attempt-1.out" \
  || fail "interrupted output was not preserved"
run_worker 0 after-interruption AWS_BATCH_JOB_ARRAY_INDEX=4 AWS_BATCH_JOB_ATTEMPT=2 \
  SHARD_INTERRUPT_AFTER_SECONDS=1 SHARD_CMD='sleep 2; echo ok {shard_id}'

checkpoint_command='
if [[ -s "$SHARD_CHECKPOINT_FILE" ]]; then
  read -r next <"$SHARD_CHECKPOINT_FILE"
else
  next=0
fi
while (( next < 8 )); do
  next=$((next + 1))
  printf "%s\n" "$next" >"$SHARD_CHECKPOINT_FILE.tmp"
  mv "$SHARD_CHECKPOINT_FILE.tmp" "$SHARD_CHECKPOINT_FILE"
  sleep 1
done
printf "ok %s\n" {shard_id}
'
run_worker 2 checkpoint-interrupted AWS_BATCH_JOB_ARRAY_INDEX=6 \
  SHARD_CHECKPOINT_SECONDS=1 SHARD_INTERRUPT_AFTER_SECONDS=2 \
  SHARD_CMD="$checkpoint_command"
grep -Eq '^# checkpoint_uploads=[1-9][0-9]*$' "$temp/checkpoint-interrupted.log" \
  || fail "checkpoint interruption had no successful upload"
run_worker 0 checkpoint-restored AWS_BATCH_JOB_ARRAY_INDEX=6 \
  AWS_BATCH_JOB_ATTEMPT=2 SHARD_CHECKPOINT_SECONDS=1 \
  SHARD_INTERRUPT_AFTER_SECONDS=2 SHARD_CMD="$checkpoint_command"
grep -Eq '^# checkpoint=restored bytes=[1-9][0-9]*$' "$temp/checkpoint-restored.log" \
  || fail "checkpoint retry did not restore nonempty state"
[[ $(fetch "$base/shards/shard-00006.out") == "ok 6" ]] \
  || fail "checkpoint retry output differs from uninterrupted output"
success_key=$(aws s3api list-objects-v2 --bucket "$bucket" \
  --prefix checkpoints/t/shard-00006. --query 'Contents[0].Key' --output text)
[[ $(aws s3api head-object --bucket "$bucket" --key "$success_key" \
  --query ContentLength --output text) == 0 ]] \
  || fail "verified shard left a nonempty checkpoint"

mkdir -p "$temp/fail-bin"
cat >"$temp/fail-bin/aws" <<'SH'
#!/usr/bin/env bash
if [[ "$1 $2" == "s3 cp" && "$4" == s3://*/checkpoints/* && ! -s "$3" ]]; then
  count=0
  [[ ! -f "$CHECKPOINT_DISCARD_STATE" ]] || read -r count <"$CHECKPOINT_DISCARD_STATE"
  count=$((count + 1))
  printf '%s\n' "$count" >"$CHECKPOINT_DISCARD_STATE"
  if [[ "$CHECKPOINT_DISCARD_MODE" == always || "$count" == 1 ]]; then
    echo "injected checkpoint discard failure" >&2
    exit 1
  fi
fi
if [[ "$1 $2" == "s3 cp" && "${FAIL_REJECTED_PRESERVATION:-0}" == 1 &&
      -f "$CHECKPOINT_DISCARD_STATE" &&
      ( "$4" == s3://*/rejected/* || "$4" == s3://*/shards/*.log ) ]]; then
  echo "injected rejected artifact upload failure" >&2
  exit 1
fi
if [[ "$1 $2" == "s3 cp" && "${FAIL_OUTPUT_UPLOAD:-0}" == 1 && "$4" == s3://*/shards/*.out ]]; then
  echo "injected output upload failure" >&2
  exit 1
fi
exec "$REAL_AWS" "$@"
SH
chmod +x "$temp/fail-bin/aws"
discard_command='
for n in 1 2 3; do
  printf "%s\n" "$n" >"$SHARD_CHECKPOINT_FILE.tmp"
  mv "$SHARD_CHECKPOINT_FILE.tmp" "$SHARD_CHECKPOINT_FILE"
  sleep 1
done
echo partial {shard_id}
exit 7
'
run_worker 1 discard-retry AWS_BATCH_JOB_ARRAY_INDEX=7 SHARD_CHECKPOINT_SECONDS=1 \
  SHARD_CMD="$discard_command" PATH="$temp/fail-bin:$PATH" REAL_AWS="$real_aws" \
  CHECKPOINT_DISCARD_MODE=once CHECKPOINT_DISCARD_STATE="$temp/discard-once-count"
discard_key=$(aws s3api list-objects-v2 --bucket "$bucket" \
  --prefix checkpoints/t/shard-00007. --query 'Contents[0].Key' --output text)
discard_size=$(aws s3api head-object --bucket "$bucket" --key "$discard_key" \
  --query ContentLength --output text)
[[ "$discard_size" == 0 ]] || fail "transient discard failure did not clear the checkpoint"
[[ $(cat "$temp/discard-once-count") == 2 ]] \
  || fail "checkpoint discard was not retried after its first failure"

run_worker 4 discard-blocked AWS_BATCH_JOB_ARRAY_INDEX=8 SHARD_CHECKPOINT_SECONDS=1 \
  SHARD_CMD="$discard_command" PATH="$temp/fail-bin:$PATH" REAL_AWS="$real_aws" \
  CHECKPOINT_DISCARD_MODE=always CHECKPOINT_DISCARD_STATE="$temp/discard-always-count"
grep -q 'could not discard checkpoint after 3 attempts: s3://' "$temp/discard-blocked.log" \
  || fail "persistent discard failure did not report the blocked key"
[[ $(cat "$temp/discard-always-count") == 3 ]] \
  || fail "persistent discard failure did not stop after three attempts"

for failure in command validation; do
  command=$discard_command
  shard=9
  if [[ "$failure" == validation ]]; then
    command=${command%exit 7*}
    shard=10
  fi
  label="discard-and-preservation-failure-$failure"
  run_worker 4 "$label" AWS_BATCH_JOB_ARRAY_INDEX="$shard" SHARD_CHECKPOINT_SECONDS=1 \
    SHARD_CMD="$command" PATH="$temp/fail-bin:$PATH" REAL_AWS="$real_aws" \
    CHECKPOINT_DISCARD_MODE=always CHECKPOINT_DISCARD_STATE="$temp/$label-count" \
    FAIL_REJECTED_PRESERVATION=1
  grep -q 'could not upload shard log after checkpoint discard failure' "$temp/$label.log" \
    || fail "$failure did not report the failed fallback log upload"
done

run_worker 0 success-clear-failure AWS_BATCH_JOB_ARRAY_INDEX=12 SHARD_CHECKPOINT_SECONDS=1 \
  SHARD_CMD="${discard_command%echo partial*}echo ok {shard_id}" \
  PATH="$temp/fail-bin:$PATH" REAL_AWS="$real_aws" \
  CHECKPOINT_DISCARD_MODE=always CHECKPOINT_DISCARD_STATE="$temp/success-clear-count"
grep -q 'warning: could not clear checkpoint of verified shard' "$temp/success-clear-failure.log" \
  || fail "failed checkpoint clear after success was not reported"
[[ $(fetch "$base/shards/shard-00012.out") == "ok 12" ]] \
  || fail "failed checkpoint clear changed a verified shard's output"

run_worker 2 output-upload-failure AWS_BATCH_JOB_ARRAY_INDEX=11 \
  PATH="$temp/fail-bin:$PATH" REAL_AWS="$real_aws" FAIL_OUTPUT_UPLOAD=1
fetch "$base/shards/shard-00011.log" | grep -q '^# total=' \
  && fail "timing recorded before the output was verified"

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
