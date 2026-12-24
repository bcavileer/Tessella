#!/usr/bin/env bash
set -Eeuo pipefail
attempt_started=$(date +%s)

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
checkpoint_seconds=${SHARD_CHECKPOINT_SECONDS:-0}
interrupt_after=${SHARD_INTERRUPT_AFTER_SECONDS:-0}
[[ "$checkpoint_seconds" =~ ^[0-9]+$ ]] ||
  fail_config "invalid SHARD_CHECKPOINT_SECONDS"
[[ "$interrupt_after" =~ ^[0-9]+$ ]] ||
  fail_config "invalid SHARD_INTERRUPT_AFTER_SECONDS"
command -v aws >/dev/null || fail_infra "aws CLI is required"
command -v sha256sum >/dev/null || fail_infra "sha256sum is required"
command -v sync >/dev/null || fail_infra "sync is required"
command -v timeout >/dev/null || fail_infra "timeout is required"
if (( checkpoint_seconds > 0 )); then
  command -v setsid >/dev/null || fail_infra "setsid is required for checkpoint interruption"
fi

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
checkpoint_tmp="$work_dir/${shard_name}.checkpoint.upload.tmp"
empty_checkpoint="$work_dir/empty.checkpoint"
: >"$empty_checkpoint"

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
checkpoint_key=
checkpoint_uri=
checkpoint_file=
last_checkpoint_hash=
restored_bytes=0
checkpoint_uploads=0
uploaded_checkpoint=false
if (( checkpoint_seconds > 0 )); then
  checkpoint_identity=$(python3 - "$BUILD_SHA" "$command_line" <<'PY'
import hashlib
import sys

identity = sys.argv[1].encode("utf-8") + b"\0" + sys.argv[2].encode("utf-8")
print(hashlib.sha256(identity).hexdigest()[:16])
PY
  ) || fail_infra "could not fingerprint checkpoint identity"
  checkpoint_key="checkpoints/${RUN_ID}/${shard_name}.${checkpoint_identity}.ckpt"
  checkpoint_uri="s3://${bucket}/${checkpoint_key}"
  checkpoint_file="$work_dir/${shard_name}.checkpoint"
fi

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

checkpoint_header=
if (( checkpoint_seconds > 0 )); then
  export SHARD_CHECKPOINT_FILE=$checkpoint_file
  if checkpoint_size=$(aws s3api head-object --bucket "$bucket" --key "$checkpoint_key" \
    --query ContentLength --output text 2>"$work_dir/checkpoint-head.err"); then
    [[ "$checkpoint_size" =~ ^[0-9]+$ ]] ||
      fail_infra "S3 returned an invalid checkpoint length for $checkpoint_uri"
    if (( checkpoint_size > 0 )); then
      aws s3 cp "$checkpoint_uri" "$checkpoint_file" --only-show-errors ||
        fail_infra "could not download checkpoint $checkpoint_uri"
      restored_bytes=$(wc -c <"$checkpoint_file")
      if (( restored_bytes > 0 )); then
        last_checkpoint_hash=$(sha256sum "$checkpoint_file" | awk '{print $1}')
        checkpoint_header="# checkpoint=restored bytes=${restored_bytes}"
      else
        checkpoint_header="# checkpoint=none"
      fi
    else
      checkpoint_header="# checkpoint=none"
    fi
  else
    if grep -Eqi '404|not found|nosuchkey' "$work_dir/checkpoint-head.err"; then
      checkpoint_header="# checkpoint=none"
    else
      cat "$work_dir/checkpoint-head.err" >&2
      fail_infra "could not check checkpoint $checkpoint_uri"
    fi
  fi
else
  unset SHARD_CHECKPOINT_FILE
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
  if (( checkpoint_seconds > 0 )); then
    printf '%s\n' "$checkpoint_header"
  fi
} | tee -a "$log_tmp"
sync -f "$log_tmp" || fail_infra "could not fsync attempt header"
aws s3 cp "$log_tmp" "$remote_log" --only-show-errors ||
  fail_infra "could not upload attempt header"

err_pipe="$work_dir/stderr.pipe"
mkfifo "$err_pipe"
tee -a "$log_tmp" <"$err_pipe" >&2 &
stderr_logger_pid=$!
started=$(date +%s)
intentional_interrupt=false
set +e
if (( checkpoint_seconds > 0 )); then
  setsid bash -c "$command_line" >"$out_tmp" 2>"$err_pipe" &
elif (( interrupt_after > 0 && attempt == 1 )); then
  timeout --signal=TERM --kill-after=10 "$interrupt_after" \
    bash -c "$command_line" >"$out_tmp" 2>"$err_pipe" &
else
  bash -c "$command_line" >"$out_tmp" 2>"$err_pipe" &
fi
command_pid=$!
if (( checkpoint_seconds > 0 )); then
  while kill -0 "$command_pid" 2>/dev/null; do
    sleep "$checkpoint_seconds"
    kill -0 "$command_pid" 2>/dev/null || break
    if [[ -s "$checkpoint_file" ]]; then
      if ! cp "$checkpoint_file" "$checkpoint_tmp"; then
        printf 'worker: could not snapshot checkpoint file\n' >&2
      elif sync -f "$checkpoint_tmp"; then
        current_checkpoint_hash=$(sha256sum "$checkpoint_tmp" | awk '{print $1}')
        if [[ "$current_checkpoint_hash" != "$last_checkpoint_hash" ]]; then
          if aws s3 cp "$checkpoint_tmp" "$checkpoint_uri" --only-show-errors \
            >"$work_dir/checkpoint-upload.out" 2>"$work_dir/checkpoint-upload.err"; then
            last_checkpoint_hash=$current_checkpoint_hash
            checkpoint_uploads=$((checkpoint_uploads + 1))
            uploaded_checkpoint=true
          else
            printf 'worker: checkpoint upload failed: %s\n' \
              "$(tr '\n' ' ' <"$work_dir/checkpoint-upload.err")" >&2
            printf '# checkpoint_upload_failed=%s\n' \
              "$(tr '\n' ' ' <"$work_dir/checkpoint-upload.err")" >>"$log_tmp"
          fi
        fi
      else
        printf 'worker: could not fsync checkpoint snapshot\n' >&2
      fi
    fi
    elapsed=$(($(date +%s) - started))
    if (( interrupt_after > 0 && attempt == 1 && elapsed >= interrupt_after )) &&
      [[ "$uploaded_checkpoint" == true ]]; then
      kill -TERM -- "-$command_pid" 2>/dev/null || true
      sleep 1
      kill -KILL -- "-$command_pid" 2>/dev/null || true
      intentional_interrupt=true
      break
    fi
  done
fi
wait "$command_pid"
command_status=$?
set -e
wait "$stderr_logger_pid" || fail_infra "could not stream command errors"
elapsed=$(($(date +%s) - started))
printf '# wall=%s\n' "$elapsed" >>"$log_tmp"
if (( checkpoint_seconds > 0 )); then
  printf '# checkpoint_uploads=%s\n' "$checkpoint_uploads" | tee -a "$log_tmp"
fi
sync -f "$out_tmp" "$log_tmp" || fail_infra "could not fsync shard files"

rejected_uri="s3://${bucket}/rejected/${RUN_ID}/${base_key%%/*}/${shard_name}.${AWS_BATCH_JOB_ID:-local}.attempt-${attempt}.out"
preserve_rejected() {
  local reason=$1
  printf '# output_rejected=%s\n' "$reason" >>"$log_tmp"
  if ! sync -f "$out_tmp" "$log_tmp"; then
    printf 'worker: could not fsync rejected shard files\n' >&2
    return 1
  fi
  if ! aws s3 cp "$out_tmp" "$rejected_uri" --only-show-errors; then
    printf 'worker: could not upload rejected shard output to %s\n' "$rejected_uri" >&2
    return 1
  fi
  if ! aws s3 cp "$log_tmp" "$remote_log" --only-show-errors; then
    printf 'worker: could not upload rejected shard log to %s\n' "$remote_log" >&2
    return 1
  fi
}

discard_checkpoint() {
  (( checkpoint_seconds > 0 )) || return 0
  local discard_attempt
  for discard_attempt in 1 2 3; do
    if aws s3 cp "$empty_checkpoint" "$checkpoint_uri" --only-show-errors \
      >"$work_dir/checkpoint-discard.out" 2>"$work_dir/checkpoint-discard.err"; then
      return 0
    fi
    if (( discard_attempt < 3 )); then
      printf 'worker: checkpoint discard attempt %s failed; retrying\n' \
        "$discard_attempt" >&2
      sleep "$discard_attempt"
    fi
  done
  printf 'worker: could not discard checkpoint after 3 attempts: %s\n' \
    "$checkpoint_uri" >&2
  return 1
}

discard_or_block_retry() {
  local reason=$1
  if discard_checkpoint; then
    return 0
  fi
  printf '# checkpoint_discard_failed=%s\n' "$checkpoint_uri" >>"$log_tmp" ||
    printf 'worker: could not record checkpoint discard failure in shard log\n' >&2
  if ! preserve_rejected "$reason"; then
    printf 'worker: failed to preserve rejected output or log\n' >&2
    aws s3 cp "$log_tmp" "$remote_log" --only-show-errors ||
      printf 'worker: could not upload shard log after checkpoint discard failure\n' >&2
  fi
  exit 4
}

if [[ "$intentional_interrupt" == true ]] ||
  (( checkpoint_seconds == 0 && interrupt_after > 0 && attempt == 1 && command_status == 124 )); then
  if ! preserve_rejected "deliberate interruption hook"; then
    printf 'worker: failed to preserve interrupted output or log\n' >&2
  fi
  fail_infra "deliberate interruption after ${interrupt_after}s"
fi
if (( command_status != 0 )); then
  printf '# command_exit=%s\n' "$command_status" >>"$log_tmp"
  discard_or_block_retry "command exit ${command_status}"
  if ! preserve_rejected "command exit ${command_status}"; then
    printf 'worker: failed to preserve rejected output or log\n' >&2
  fi
  fail_shard "shard command exited $command_status"
fi

if ! valid_output "$out_tmp" "$work_dir/validator.log"; then
  cat "$work_dir/validator.log" >>"$log_tmp"
  discard_or_block_retry "validation failed"
  if ! preserve_rejected "validation failed"; then
    printf 'worker: failed to preserve rejected output or log\n' >&2
  fi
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
# A finished shard has nothing to resume; leaving state would trip the checkpoint guard.
discard_checkpoint ||
  printf 'warning: could not clear checkpoint of verified shard: %s\n' "$checkpoint_uri" >&2
# Durable attempt time for `run.py status`, recorded only once the output is verified.
printf '# total=%s\n' "$(($(date +%s) - attempt_started))" >>"$log_tmp"
aws s3 cp "$log_tmp" "$remote_log" --only-show-errors ||
  printf 'warning: could not upload shard timing\n' >&2
