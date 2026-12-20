#!/usr/bin/env bash
set -Eeuo pipefail

fail_infra() {
  printf 'worker: %s\n' "$*" >&2
  exit 2
}

fail_shard() {
  printf 'worker: %s\n' "$*" >&2
  exit 1
}

: "${S3_BASE:?S3_BASE must be s3://bucket/prefix/run_id}"
: "${SHARD_CMD:?SHARD_CMD must contain {shard_id}}"
shard_count_key=${SHARD_COUNT_KEY:-weighted_leaves}
[[ "$S3_BASE" == s3://* ]] || fail_infra "S3_BASE must be an s3:// URI"
[[ "$SHARD_CMD" == *'{shard_id}'* ]] || fail_infra "SHARD_CMD must contain {shard_id}"
[[ "$shard_count_key" =~ ^[A-Za-z_][A-Za-z_0-9]*$ ]] || fail_infra "invalid SHARD_COUNT_KEY"
command -v aws >/dev/null || fail_infra "aws CLI is required"
command -v sha256sum >/dev/null || fail_infra "sha256sum is required"
command -v sync >/dev/null || fail_infra "sync is required"

if [[ -n "${SHARD_ID:-}" ]]; then
  shard_id=$SHARD_ID
else
  array_index=${AWS_BATCH_JOB_ARRAY_INDEX:-0}
  [[ "$array_index" =~ ^[0-9]{1,5}$ ]] || fail_infra "invalid AWS_BATCH_JOB_ARRAY_INDEX"
  if [[ -n "${SHARD_LIST:-}" ]]; then
    list_file=$(mktemp)
    if ! aws s3 cp "$SHARD_LIST" "$list_file" --only-show-errors; then
      rm -f "$list_file"
      fail_infra "could not download SHARD_LIST"
    fi
    shard_id=$(sed -n "$((array_index + 1))p" "$list_file")
    rm -f "$list_file"
  else
    shard_id=$array_index
  fi
fi
[[ "$shard_id" =~ ^[0-9]{1,5}$ ]] || fail_infra "invalid shard id: $shard_id"
printf -v shard_name 'shard-%05d' "$((10#$shard_id))"

bucket_and_key=${S3_BASE#s3://}
bucket=${bucket_and_key%%/*}
base_key=${bucket_and_key#*/}
[[ -n "$bucket" && "$base_key" != "$bucket_and_key" ]] || fail_infra "S3_BASE must include a key prefix"
remote_prefix="s3://${bucket}/${base_key%/}/shards/${shard_name}"
work_dir=$(mktemp -d)
trap 'rm -rf "$work_dir"' EXIT

remote_exists() {
  local key=$1
  local found
  if ! found=$(aws s3api list-objects-v2 --bucket "$bucket" --prefix "$key" \
    --max-keys 1 --query 'Contents[0].Key' --output text 2>"$work_dir/list.err"); then
    cat "$work_dir/list.err" >&2
    fail_infra "could not list remote object"
  fi
  [[ "$found" == "$key" ]]
}

valid_output() {
  local output=$1
  if [[ -n "${SHARD_VALIDATE_CMD:-}" ]]; then
    SHARD_OUT="$output" bash -c "$SHARD_VALIDATE_CMD"
  else
    python3 - "$output" "$shard_count_key" <<'PY'
import re
import sys
from fractions import Fraction

text = open(sys.argv[1], encoding="utf-8").read()
count_key = re.escape(sys.argv[2])
fields = (
    (r"^exact time \S+[ \t]+vol = (-?\d+)(?:/(\d+))?$", "vol"),
    (r"^c = (-?\d+)(?:/(\d+))?$", "c"),
)
for pattern, _ in fields:
    matches = re.findall(pattern, text, re.MULTILINE)
    if len(matches) != 1 or (matches[0][1] and int(matches[0][1]) == 0):
        raise SystemExit(1)
    Fraction(int(matches[0][0]), int(matches[0][1] or "1"))
if len(re.findall(rf"^{count_key} \d+$", text, re.MULTILINE)) != 1:
    raise SystemExit(1)
PY
  fi
}

remote_sha="${remote_prefix}.sha256"
if remote_exists "${base_key%/}/shards/${shard_name}.sha256"; then
  if ! aws s3 cp "$remote_sha" "$work_dir/remote.sha256" --only-show-errors; then
    fail_infra "could not download remote checksum"
  fi
  if remote_exists "${base_key%/}/shards/${shard_name}.out"; then
    if ! aws s3 cp "${remote_prefix}.out" "$work_dir/remote.out" --only-show-errors; then
      fail_infra "could not download remote output"
    fi
    expected=$(awk 'NR == 1 {print $1}' "$work_dir/remote.sha256")
    actual=$(sha256sum "$work_dir/remote.out" | awk '{print $1}')
    if [[ "$expected" =~ ^[[:xdigit:]]{64}$ && "${expected,,}" == "$actual" ]] &&
      valid_output "$work_dir/remote.out"; then
      printf 'shard %s already verified; skipping\n' "$shard_id"
      exit 0
    fi
  fi
fi

out_tmp="$work_dir/${shard_name}.out.tmp"
log_tmp="$work_dir/${shard_name}.log.tmp"
if remote_exists "${base_key%/}/shards/${shard_name}.log"; then
  if ! aws s3 cp "${remote_prefix}.log" "$work_dir/previous.log" --only-show-errors; then
    fail_infra "could not download previous shard log"
  fi
  cat "$work_dir/previous.log" >"$log_tmp"
fi
{
  printf '# shard=%s attempt=%s host=%s build_sha=%s start=%s\n' \
    "$shard_id" "${AWS_BATCH_JOB_ATTEMPT:-1}" "$(hostname)" \
    "${BUILD_SHA:-unknown}" "$(date -u +%FT%TZ)"
} >>"$log_tmp"
sync -f "$log_tmp" || fail_infra "could not fsync attempt header"
aws s3 cp "$log_tmp" "${remote_prefix}.log" --only-show-errors ||
  fail_infra "could not upload attempt header"

if [[ ",${FAIL_SHARDS:-}," == *",$shard_id,"* ]]; then
  started=$(date +%s)
  printf 'forced failure for smoke test\n' >>"$log_tmp"
  printf '# wall=%s\n' "$(($(date +%s) - started))" >>"$log_tmp"
  sync -f "$log_tmp" || fail_infra "could not fsync failed attempt log"
  aws s3 cp "$log_tmp" "${remote_prefix}.log" --only-show-errors ||
    fail_infra "forced shard failed and its log could not be uploaded"
  fail_shard "forced failure for shard $shard_id"
fi

command_line=${SHARD_CMD//\{shard_id\}/$shard_id}
started=$(date +%s)
set +e
bash -c "$command_line" >"$out_tmp" 2>>"$log_tmp"
command_status=$?
set -e
elapsed=$(($(date +%s) - started))
printf '# wall=%s\n' "$elapsed" >>"$log_tmp"
sync -f "$out_tmp" "$log_tmp" || fail_infra "could not fsync shard files"

if (( command_status != 0 )); then
  printf '# command_exit=%s\n' "$command_status" >>"$log_tmp"
  sync -f "$log_tmp" || fail_infra "could not fsync failed attempt log"
  aws s3 cp "$log_tmp" "${remote_prefix}.log" --only-show-errors ||
    fail_infra "shard failed and its log could not be uploaded"
  fail_shard "shard command exited $command_status"
fi
if ! valid_output "$out_tmp"; then
  printf '# output_validation=failed\n' >>"$log_tmp"
  sync -f "$log_tmp" || fail_infra "could not fsync invalid attempt log"
  aws s3 cp "$log_tmp" "${remote_prefix}.log" --only-show-errors ||
    fail_infra "invalid shard output and its log could not be uploaded"
  fail_shard "shard output failed validation"
fi

out_file="$work_dir/${shard_name}.out"
log_file="$work_dir/${shard_name}.log"
sha_file="$work_dir/${shard_name}.sha256"
mv "$out_tmp" "$out_file"
mv "$log_tmp" "$log_file"
sha_tmp="$work_dir/${shard_name}.sha256.tmp"
local_hash=$(sha256sum "$out_file" | awk '{print $1}')
printf '%s  %s.out\n' "$local_hash" "$shard_name" >"$sha_tmp"
sync -f "$sha_tmp" || fail_infra "could not fsync checksum"
mv "$sha_tmp" "$sha_file"
sync -f "$work_dir" || fail_infra "could not fsync shard directory"

aws s3 cp "$log_file" "${remote_prefix}.log" --only-show-errors ||
  fail_infra "could not upload shard log"
aws s3 cp "$out_file" "${remote_prefix}.out" --only-show-errors ||
  fail_infra "could not upload shard output"
aws s3 cp "$sha_file" "$remote_sha" --only-show-errors ||
  fail_infra "could not upload shard checksum"

if ! aws s3 cp "${remote_prefix}.out" "$work_dir/verified.out" --only-show-errors; then
  fail_infra "could not download uploaded shard output for verification"
fi
uploaded_hash=$(sha256sum "$work_dir/verified.out" | awk '{print $1}')
local_hash=$(awk '{print $1}' "$sha_file")
[[ "$uploaded_hash" == "$local_hash" ]] || fail_infra "uploaded output checksum mismatch"
valid_output "$work_dir/verified.out" || fail_infra "uploaded output failed validation"
printf 'shard %s uploaded and verified\n' "$shard_id"
