#!/usr/bin/env bash
set -Eeuo pipefail

usage() {
  echo "Usage: $0 {pilot|full|tiny}" >&2
  echo "Set JOB_QUEUE, JOB_DEFINITION, and S3_BASE." >&2
  echo "For full, also set PILOT_WALL_SECONDS to the pilot's measured wall time." >&2
  exit 2
}

[[ $# -eq 1 ]] || usage
stage=$1
case "$stage" in
  pilot) timeout_seconds=7200 ;;
  full)
    [[ "${PILOT_WALL_SECONDS:-}" =~ ^[1-9][0-9]*$ ]] || {
      echo "full requires PILOT_WALL_SECONDS, the pilot's measured wall time in seconds" >&2
      exit 2
    }
    # The runbook puts the full run at about 43 times the pilot's work; allow twice that.
    timeout_seconds=$((PILOT_WALL_SECONDS * 43 * 2))
    ;;
  tiny) timeout_seconds=900 ;;
  *) usage ;;
esac

: "${JOB_QUEUE:?set JOB_QUEUE}"
: "${JOB_DEFINITION:?set JOB_DEFINITION}"
: "${S3_BASE:?set S3_BASE to s3://bucket/prefix/run_id}"
command -v aws >/dev/null || { echo "aws CLI is required" >&2; exit 2; }

request=$(mktemp)
trap 'rm -f "$request"' EXIT
python3 - "$JOB_QUEUE" "$JOB_DEFINITION" "$S3_BASE" "$stage" "$timeout_seconds" >"$request" <<'PY'
import json
import re
import sys

queue, definition, base, stage, timeout = sys.argv[1:]
run_id = base.rstrip("/").split("/")[-1]
if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]{0,63}", run_id):
    raise SystemExit("S3_BASE must end with a valid run ID")
command = f"bash /opt/workload/bin/deep-rows.sh run {stage} {{shard_id}}"
validator = (
    f"python3 /opt/workload/bin/deep_rows.py validate-output "
    f"--stage {stage} \"$SHARD_OUT\""
)
request = {
    "jobName": f"deep-rows-{stage}-{run_id}"[:128],
    "jobQueue": queue,
    "jobDefinition": definition,
    "retryStrategy": {"attempts": 1},
    "timeout": {"attemptDurationSeconds": int(timeout)},
    "containerOverrides": {
        "vcpus": 4,
        "memory": 6144,
        "environment": [
            {"name": "S3_BASE", "value": base},
            {"name": "SHARD_CMD", "value": command},
            {"name": "SHARD_VALIDATE_CMD", "value": validator},
            {"name": "OMP_NUM_THREADS", "value": "4"},
        ],
    },
}
print(json.dumps(request))
PY
aws batch submit-job --cli-input-json "file://${request}"
