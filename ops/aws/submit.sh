#!/usr/bin/env bash
set -Eeuo pipefail

usage() {
  echo "Usage: $0 full [shard-count] | smoke | retry <retry-list-s3-uri>" >&2
  echo "Set JOB_QUEUE, JOB_DEFINITION, S3_BASE, and SHARD_CMD." >&2
  exit 2
}

[[ $# -ge 1 ]] || usage
: "${JOB_QUEUE:?set JOB_QUEUE}"
: "${JOB_DEFINITION:?set JOB_DEFINITION}"
: "${S3_BASE:?set S3_BASE to s3://bucket/prefix/run_id}"
: "${SHARD_CMD:?set SHARD_CMD with {shard_id}}"
command -v aws >/dev/null || { echo "aws CLI is required" >&2; exit 2; }

mode=$1
shift
size=
shard_list=
fail_shards=${FAIL_SHARDS:-}
case "$mode" in
  full)
    size=${1:-2000}
    ;;
  smoke)
    size=20
    fail_shards=${FAIL_SHARDS:-3}
    ;;
  retry)
    [[ $# -eq 1 ]] || usage
    shard_list=$1
    [[ "$shard_list" == s3://* ]] || { echo "retry list must be an S3 URI" >&2; exit 2; }
    size=$(aws s3 cp "$shard_list" - --only-show-errors | awk 'NF {n++} END {print n+0}')
    (( size > 0 )) || { echo "retry list is empty" >&2; exit 2; }
    ;;
  *)
    usage
    ;;
esac
[[ "$size" =~ ^[0-9]+$ ]] && (( size > 0 && size <= 10000 )) ||
  { echo "array size must be in 1..10000" >&2; exit 2; }

request=$(mktemp)
trap 'rm -f "$request"' EXIT
python3 - "$JOB_QUEUE" "$JOB_DEFINITION" "$mode" "$size" "$S3_BASE" "$SHARD_CMD" \
  "${SHARD_VALIDATE_CMD:-}" "$shard_list" "$fail_shards" >"$request" <<'PY'
import json
import os
import sys

queue, definition, mode, size, base, command, validator, shard_list, fail = sys.argv[1:]
run_id = base.rstrip("/").split("/")[-1]
job_suffix = "".join(char if char.isalnum() or char in "-_" else "-" for char in run_id)
environment = [
    {"name": "S3_BASE", "value": base},
    {"name": "SHARD_CMD", "value": command},
    {"name": "FAIL_SHARDS", "value": fail},
]
if validator:
    environment.append({"name": "SHARD_VALIDATE_CMD", "value": validator})
if os.environ.get("SHARD_COUNT_KEY"):
    environment.append({"name": "SHARD_COUNT_KEY", "value": os.environ["SHARD_COUNT_KEY"]})
if shard_list:
    environment.append({"name": "SHARD_LIST", "value": shard_list})
request = {
    "jobName": f"shard-{mode}-{job_suffix}",
    "jobQueue": queue,
    "jobDefinition": definition,
    "containerOverrides": {"environment": environment},
}
if int(size) > 1:
    request["arrayProperties"] = {"size": int(size)}
print(json.dumps(request))
PY
aws batch submit-job --cli-input-json "file://${request}"
