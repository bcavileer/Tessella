#!/usr/bin/env bash
set -Eeuo pipefail

fail_config() {
  printf 'worker: configuration error: %s\n' "$*" >&2
  exit 3
}

fail_infra() {
  printf 'worker: infrastructure error: %s\n' "$*" >&2
  exit 2
}

fail_shard() {
  printf 'worker: shard failed: %s\n' "$*" >&2
  exit 1
}

: "${S3_BASE:?S3_BASE is required}"
: "${RUN_ID:?RUN_ID is required}"
: "${SHARD_CMD:?SHARD_CMD must contain {shard_id}}"
: "${SHARD_VALIDATE_CMD:?SHARD_VALIDATE_CMD is required}"
: "${BUILD_SHA:?BUILD_SHA is required}"
[[ "$BUILD_SHA" != unknown ]] || fail_config "BUILD_SHA must identify the image source"
[[ "$S3_BASE" == s3://* ]] || fail_config "S3_BASE must be an s3:// URI"
[[ "$RUN_ID" =~ ^[a-z0-9][a-z0-9-]{0,39}$ ]] || fail_config "invalid RUN_ID"
[[ "$SHARD_CMD" == *'{shard_id}'* ]] || fail_config "SHARD_CMD must contain {shard_id}"
command -v aws >/dev/null || fail_infra "aws CLI is required"
command -v sha256sum >/dev/null || fail_infra "sha256sum is required"
command -v sync >/dev/null || fail_infra "sync is required"
command -v timeout >/dev/null || fail_infra "timeout is required"

if [[ -n "${SHARD_ID:-}" ]]; then
  shard_id=$SHARD_ID
else
  array_index=${AWS_BATCH_JOB_ARRAY_INDEX:-0}
  [[ "$array_index" =~ ^[0-9]{1,5}$ ]] || fail_config "invalid AWS_BATCH_JOB_ARRAY_INDEX"
  if [[ -n "${SHARD_LIST:-}" ]]; then
    list_file=$(mktemp)
    if ! aws s3 cp "$SHARD_LIST" "$list_file" --only-show-errors; then
      rm -f "$list_file"
      fail_infra "could not download SHARD_LIST"
    fi
    shard_id=$(python3 - "$list_file" "$array_index" <<'PY'
import sys

lines = [line.strip() for line in open(sys.argv[1], encoding="utf-8") if line.strip()]
index = int(sys.argv[2])
if index >= len(lines) or any(not line.isdecimal() for line in lines):
    raise SystemExit(1)
print(lines[index])
PY
    ) || {
      rm -f "$list_file"
      fail_config "SHARD_LIST does not contain a valid shard for this array index"
    }
    rm -f "$list_file"
  else
    shard_id=$array_index
  fi
fi
[[ "$shard_id" =~ ^[0-9]{1,5}$ ]] || fail_config "invalid shard id: $shard_id"
printf -v shard_name 'shard-%05d' "$((10#$shard_id))"

bucket_and_key=${S3_BASE#s3://}
bucket=${bucket_and_key%%/*}
base_key=${bucket_and_key#*/}
[[ -n "$bucket" && "$base_key" != "$bucket_and_key" ]] || fail_config "S3_BASE must include a key prefix"
remote_prefix="s3://${bucket}/${base_key%/}/shards/${shard_name}"
remote_key_prefix="${base_key%/}/shards/${shard_name}"
remote_meta="${remote_prefix}.meta.json"
remote_output="${remote_prefix}.out"
remote_log="${remote_prefix}.log"
work_dir=$(mktemp -d)
trap 'rm -rf "$work_dir"' EXIT
out_tmp="$work_dir/${shard_name}.out.tmp"
log_tmp="$work_dir/${shard_name}.log.tmp"
meta_tmp="$work_dir/${shard_name}.meta.json.tmp"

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
  local validator_log=$2
  if ! SHARD_OUT="$output" bash -c "$SHARD_VALIDATE_CMD" >"$validator_log" 2>&1; then
    if [[ -s "$validator_log" ]]; then
      cat "$validator_log" >&2
    fi
    return 1
  fi
  if [[ -s "$validator_log" ]]; then
    cat "$validator_log" >&2
  fi
  return 0
}

command_line=${SHARD_CMD//\{shard_id\}/$shard_id}
attempt=${AWS_BATCH_JOB_ATTEMPT:-1}

metadata_matches() {
  python3 - "$1" "$2" "$BUILD_SHA" "$command_line" <<'PY'
import json
import sys

try:
    metadata = json.load(open(sys.argv[1], encoding="utf-8"))
except (OSError, UnicodeDecodeError, json.JSONDecodeError):
    raise SystemExit(1)
raise SystemExit(0 if (
    isinstance(metadata, dict)
    and metadata.get("sha256") == sys.argv[2]
    and metadata.get("build_sha") == sys.argv[3]
    and metadata.get("command") == sys.argv[4]
) else 1)
PY
}

if remote_exists "${remote_key_prefix}.meta.json" &&
  remote_exists "${remote_key_prefix}.out"; then
  aws s3 cp "$remote_meta" "$work_dir/remote.meta.json" --only-show-errors ||
    fail_infra "could not download remote metadata"
  aws s3 cp "$remote_output" "$work_dir/remote.out" --only-show-errors ||
    fail_infra "could not download remote output"
  remote_hash=$(sha256sum "$work_dir/remote.out" | awk '{print $1}')
  if metadata_matches "$work_dir/remote.meta.json" "$remote_hash" &&
    valid_output "$work_dir/remote.out" "$work_dir/skip-validator.log"; then
    printf 'shard %s already verified; skipping\n' "$shard_id"
    exit 0
  fi
fi

if remote_exists "${remote_key_prefix}.log"; then
  aws s3 cp "$remote_log" "$log_tmp" --only-show-errors ||
    fail_infra "could not download previous shard log"
  printf '\n' >>"$log_tmp"
fi
header="# shard=${shard_id} attempt=${attempt} build_sha=${BUILD_SHA} start=$(date -u +%FT%TZ)"
{
  printf '%s\n' "$header"
  printf '# job_id=%s array_index=%s compute_environment=%s\n' \
    "${AWS_BATCH_JOB_ID:-local}" "${AWS_BATCH_JOB_ARRAY_INDEX:-local}" \
    "${AWS_BATCH_CE_NAME:-local}"
  printf '# vcpus=%s memory_mib=%s capacity=%s\n' \
    "${JOB_VCPUS:-unknown}" "${JOB_MEMORY_MIB:-unknown}" \
    "${CAPACITY_TYPE:-unknown}"
  printf '# command=%s\n# validator=%s\n' "$command_line" "$SHARD_VALIDATE_CMD"
} | tee -a "$log_tmp"
sync -f "$log_tmp" || fail_infra "could not fsync attempt header"
aws s3 cp "$log_tmp" "$remote_log" --only-show-errors ||
  fail_infra "could not upload attempt header"

interrupt_after=${SHARD_INTERRUPT_AFTER_SECONDS:-0}
[[ "$interrupt_after" =~ ^[0-9]+$ ]] || fail_config "invalid SHARD_INTERRUPT_AFTER_SECONDS"
err_pipe="$work_dir/stderr.pipe"
mkfifo "$err_pipe"
tee -a "$log_tmp" <"$err_pipe" >&2 &
stderr_logger_pid=$!
started=$(date +%s)
set +e
if (( interrupt_after > 0 && attempt == 1 )); then
  timeout --signal=TERM --kill-after=10 "$interrupt_after" \
    bash -c "$command_line" >"$out_tmp" 2>"$err_pipe" &
else
  bash -c "$command_line" >"$out_tmp" 2>"$err_pipe" &
fi
command_pid=$!
wait "$command_pid"
command_status=$?
set -e
wait "$stderr_logger_pid" || fail_infra "could not stream command errors"
elapsed=$(($(date +%s) - started))
printf '# wall=%s\n' "$elapsed" >>"$log_tmp"
sync -f "$out_tmp" "$log_tmp" || fail_infra "could not fsync shard files"

rejected_uri="s3://${bucket}/rejected/${RUN_ID}/${base_key%%/*}/${shard_name}.${AWS_BATCH_JOB_ID:-local}.attempt-${attempt}.out"
preserve_rejected() {
  local reason=$1
  printf '# output_rejected=%s\n' "$reason" >>"$log_tmp"
  sync -f "$out_tmp" "$log_tmp" || fail_infra "could not fsync rejected shard files"
  aws s3 cp "$out_tmp" "$rejected_uri" --only-show-errors ||
    fail_infra "could not upload rejected shard output"
  aws s3 cp "$log_tmp" "$remote_log" --only-show-errors ||
    fail_infra "could not upload rejected shard log"
}

if (( interrupt_after > 0 && attempt == 1 && command_status == 124 )); then
  preserve_rejected "deliberate interruption hook"
  fail_infra "deliberate interruption after ${interrupt_after}s"
fi
if (( command_status != 0 )); then
  printf '# command_exit=%s\n' "$command_status" >>"$log_tmp"
  preserve_rejected "command exit ${command_status}"
  fail_shard "shard command exited $command_status"
fi

if ! valid_output "$out_tmp" "$work_dir/validator.log"; then
  cat "$work_dir/validator.log" >>"$log_tmp"
  preserve_rejected "validation failed"
  fail_shard "shard output failed validation"
fi
if [[ -s "$work_dir/validator.log" ]]; then
  cat "$work_dir/validator.log" >>"$log_tmp"
fi

local_hash=$(sha256sum "$out_tmp" | awk '{print $1}')
python3 - "$meta_tmp" "$local_hash" "$BUILD_SHA" "$command_line" <<'PY'
import json
import sys

with open(sys.argv[1], "w", encoding="utf-8") as output:
    json.dump(
        {"sha256": sys.argv[2], "build_sha": sys.argv[3], "command": sys.argv[4]},
        output,
        sort_keys=True,
    )
    output.write("\n")
PY
sync -f "$meta_tmp" "$log_tmp" || fail_infra "could not fsync shard metadata"
aws s3 cp "$log_tmp" "$remote_log" --only-show-errors ||
  fail_infra "could not upload shard log"
aws s3 cp "$out_tmp" "$remote_output" --only-show-errors ||
  fail_infra "could not upload shard output"
aws s3 cp "$meta_tmp" "$remote_meta" --only-show-errors ||
  fail_infra "could not upload shard metadata"

if ! aws s3 cp "$remote_output" "$work_dir/verified.out" --only-show-errors; then
  fail_infra "could not download uploaded shard output for verification"
fi
if ! aws s3 cp "$remote_meta" "$work_dir/verified.meta.json" --only-show-errors; then
  fail_infra "could not download uploaded shard metadata for verification"
fi
uploaded_hash=$(sha256sum "$work_dir/verified.out" | awk '{print $1}')
[[ "$uploaded_hash" == "$local_hash" ]] || fail_infra "uploaded output checksum mismatch"
metadata_matches "$work_dir/verified.meta.json" "$local_hash" ||
  fail_infra "uploaded shard metadata mismatch"
valid_output "$work_dir/verified.out" "$work_dir/upload-validator.log" ||
  fail_infra "uploaded output failed validation"
printf 'shard %s uploaded and verified\n' "$shard_id"
