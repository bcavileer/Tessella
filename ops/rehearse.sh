#!/usr/bin/env bash
# Rehearse a run profile locally: the image, the worker and the audit run as
# they would on Batch, against S3Mock instead of S3.
#
#   ops/rehearse.sh <workload> <profile>                 build this checkout
#   ops/rehearse.sh <workload> <profile> --image <ref>   use a built image
#
# The rehearsal runs the preflight; interrupts shard 0 on its first attempt
# and requires exit 2; runs every shard as a second attempt; reruns shard 0 to
# check that it is skipped; then requires the audit and gate to pass. An
# --image that is an ECR digest URI is pulled, and a pass writes
# s3://<shared bucket>/rehearsals/<workload>/<digest>.json, which `run.py deploy`
# requires. Any other --image must already be loaded, as in CI.
set -Eeuo pipefail

usage() {
  echo "usage: $0 <workload> <profile> [--image <image>]" >&2
  exit 3
}

[[ $# == 2 || ($# == 4 && $3 == --image) ]] || usage
workload=$1
profile_name=$2
image=${4:-}
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
profile="$root/workloads/$workload/runs/$profile_name.json"
[[ -f "$profile" ]] || { echo "rehearse: no profile $profile" >&2; exit 3; }

run=rehearsal
bucket=tessella-rehearsal
manifest=$(mktemp)
trap 'rm -f "$manifest"' EXIT

published=false
if [[ "$image" =~ ^[0-9]+\.dkr\.ecr\.([a-z0-9-]+)\.amazonaws\.com/.+@sha256:[a-f0-9]{64}$ ]]; then
  published=true
  aws ecr get-login-password --region "${BASH_REMATCH[1]}" \
    | docker login --username AWS --password-stdin "${image%%/*}" >/dev/null
  docker pull --quiet "$image" >/dev/null
fi
if [[ -n "$image" ]]; then
  docker image inspect "$image" >/dev/null \
    || { echo "rehearse: image $image is not loaded" >&2; exit 3; }
  build_sha=$(docker image inspect --format \
    '{{ index .Config.Labels "org.opencontainers.image.revision" }}' "$image")
else
  build_sha=$(git -C "$root" rev-parse HEAD)
  [[ -z $(git -C "$root" status --porcelain) ]] || build_sha="${build_sha}-dirty"
  image="tessella-rehearsal:${workload}"
  nice docker build --quiet --file "$root/ops/Dockerfile" \
    --build-context "workload=$root/workloads/$workload" \
    --build-arg "GIT_SHA=$build_sha" --tag "$image" "$root/ops" >/dev/null
fi
echo "rehearse: $workload/$profile_name with $image (build $build_sha)"

python3 - "$profile" "$run" "$build_sha" "$image" "$root" >"$manifest" <<'PY'
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(sys.argv[5]) / "ops"))
import run as ops

profile = ops.load_profile(Path(sys.argv[1]))
relative = str(Path(sys.argv[1]).relative_to(sys.argv[5]))
manifest = ops.build_manifest(profile, relative, sys.argv[2], sys.argv[3], sys.argv[4])
json.dump(manifest, sys.stdout, indent=2)
PY
field() {
  python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])' "$manifest" "$1"
}
shard_count=$(field shard_count)
interrupt_after=$(field interrupt_after_seconds)
checkpoint_seconds=$(field checkpoint_seconds)
attempt_timeout=$(field attempt_timeout_seconds)

(
  # shellcheck source=tests/s3mock.sh
  source "$root/ops/tests/s3mock.sh"
  s3mock_start "$bucket"
  trap s3mock_stop EXIT
  mapfile -t connect < <(s3mock_container_args)
  aws s3 cp "$manifest" "s3://$bucket/runs/$run/manifest.json" --only-show-errors

  common=(
    "${connect[@]}"
    -e "RUN_ID=$run" -e "SHARD_COUNT=$shard_count"
    -e "SHARD_VALIDATE_CMD=$(field validator)"
    -e "JOB_VCPUS=$(field vcpus)" -e "JOB_MEMORY_MIB=$(field memory_mib)"
    -e CAPACITY_TYPE=REHEARSAL
  )

  # expect <exit code> <label> <docker run options...> [-- <command...>]
  expect() {
    local want=$1 label=$2 got=0 options=() cidfile=
    shift 2
    while (( $# )) && [[ $1 != -- ]]; do options+=("$1"); shift; done
    (( $# )) && shift
    if [[ "$label" == shard-0-interrupted ]]; then
      cidfile="$logs/$label.cid"
      timeout --signal=TERM --kill-after=5 "$attempt_timeout" \
        nice docker run --rm --cidfile "$cidfile" "${common[@]}" \
        "${options[@]}" "$image" "$@" >"$logs/$label.log" 2>&1 || got=$?
      if (( got == 124 )) && [[ -s "$cidfile" ]]; then
        docker kill "$(cat "$cidfile")" >/dev/null 2>&1 || true
      fi
    else
      nice docker run --rm "${common[@]}" "${options[@]}" "$image" "$@" \
        >"$logs/$label.log" 2>&1 || got=$?
    fi
    if [[ $got != "$want" ]]; then
      echo "rehearse: $label exited $got, expected $want" >&2
      sed 's/^/  | /' "$logs/$label.log" >&2
      return 1
    fi
    echo "rehearse: $label exited $got as expected"
  }
  logs=$(mktemp -d)
  trap 'rm -rf "$logs"; s3mock_stop' EXIT

  expect 0 preflight -e SHARD_ID=0 -e "S3_BASE=s3://$bucket/preflight/$run" \
    -e "SHARD_CMD=$(field preflight_command)"

  shards=(-e "S3_BASE=s3://$bucket/runs/$run" -e "SHARD_CMD=$(field command)"
    -e "SHARD_INTERRUPT_AFTER_SECONDS=$interrupt_after"
    -e "SHARD_CHECKPOINT_SECONDS=$checkpoint_seconds")
  if (( interrupt_after > 0 )); then
    expect 2 shard-0-interrupted "${shards[@]}" \
      -e AWS_BATCH_JOB_ARRAY_INDEX=0 -e AWS_BATCH_JOB_ATTEMPT=1
    if (( checkpoint_seconds > 0 )); then
      grep -Eq '^# checkpoint_uploads=[1-9][0-9]*$' "$logs/shard-0-interrupted.log" \
        || { echo "rehearse: shard 0 was interrupted without an uploaded checkpoint" >&2; exit 1; }
      grep -q 'deliberate interruption after' "$logs/shard-0-interrupted.log" \
        || { echo "rehearse: shard 0 did not use the checkpoint interruption hook" >&2; exit 1; }
    fi
  fi
  pids=()
  for (( shard = 0; shard < shard_count; shard++ )); do
    expect 0 "shard-$shard" "${shards[@]}" \
      -e "AWS_BATCH_JOB_ARRAY_INDEX=$shard" -e AWS_BATCH_JOB_ATTEMPT=2 &
    pids+=("$!")
  done
  failed=0
  for pid in "${pids[@]}"; do wait "$pid" || failed=1; done
  (( failed == 0 ))
  if (( checkpoint_seconds > 0 )); then
    grep -Eq '^# checkpoint=restored bytes=[1-9][0-9]*$' "$logs/shard-0.log" \
      || { echo "rehearse: attempt 2 did not restore a nonempty checkpoint" >&2; exit 1; }
    restored_bytes=$(sed -n 's/^# checkpoint=restored bytes=//p' "$logs/shard-0.log" | tail -n 1)
    echo "rehearse: attempt 2 restored shard 0 checkpoint ($restored_bytes bytes)"
    control_base="s3://$bucket/runs/rehearsal-control"
    for (( shard = 0; shard < shard_count; shard++ )); do
      nice docker run --rm "${connect[@]}" \
        -e RUN_ID=rehearsal-control -e "SHARD_COUNT=$shard_count" \
        -e "SHARD_VALIDATE_CMD=$(field validator)" \
        -e "S3_BASE=$control_base" -e "SHARD_CMD=$(field command)" \
        -e SHARD_CHECKPOINT_SECONDS=0 -e SHARD_INTERRUPT_AFTER_SECONDS=0 \
        -e "AWS_BATCH_JOB_ARRAY_INDEX=$shard" -e AWS_BATCH_JOB_ATTEMPT=1 \
        "$image" >"$logs/control-$shard.log" 2>&1 || {
          echo "rehearse: uninterrupted control shard $shard failed" >&2
          sed 's/^/  | /' "$logs/control-$shard.log" >&2
          exit 1
        }
      aws s3 cp "s3://$bucket/runs/$run/shards/shard-$(printf '%05d' "$shard").out" \
        "$logs/resumed-$shard.out" --only-show-errors
      aws s3 cp "$control_base/shards/shard-$(printf '%05d' "$shard").out" \
        "$logs/control-$shard.out" --only-show-errors
      cmp -s "$logs/resumed-$shard.out" "$logs/control-$shard.out" || {
        echo "rehearse: resumed shard $shard differs from uninterrupted output" >&2
        exit 1
      }
    done
    echo "rehearse: resumed outputs match the uninterrupted run byte for byte"
  fi
  expect 0 shard-0-skip "${shards[@]}" \
    -e AWS_BATCH_JOB_ARRAY_INDEX=0 -e AWS_BATCH_JOB_ATTEMPT=3
  grep -q 'already verified' "$logs/shard-0-skip.log" \
    || { echo "rehearse: shard 0 was recomputed instead of skipped" >&2; exit 1; }

  expect 0 audit -e "S3_BASE=s3://$bucket/runs/$run" \
    -- python3 /opt/ops/verify_run.py
)

if [[ $published == true ]]; then
  shared=$(aws cloudformation list-exports \
    --query "Exports[?Name=='TessellaSharedBucketName'].Value" --output text)
  [[ -n "$shared" && "$shared" != None ]] \
    || { echo "rehearse: foundation export TessellaSharedBucketName not found" >&2; exit 1; }
  marker=$(mktemp)
  python3 - "$manifest" >"$marker" <<'PY'
import json
import sys
from datetime import datetime, timezone

manifest = json.load(open(sys.argv[1]))
json.dump({
    "image": manifest["image"],
    "build_sha": manifest["build_sha"],
    "workload": manifest["workload"],
    "profile": manifest["profile"],
    "rehearsed_at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
}, sys.stdout, indent=2)
PY
  aws s3 cp "$marker" "s3://$shared/rehearsals/$workload/${image##*@}.json" --only-show-errors
  rm -f "$marker"
  echo "rehearse: recorded the pass for $image"
fi
echo "rehearse: passed"
