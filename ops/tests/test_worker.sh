#!/usr/bin/env bash
set -Eeuo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
worker="$root/ops/worker.sh"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
mkdir -p "$temp/bin" "$temp/s3"
export FAKE_S3_ROOT="$temp/s3"
export PATH="$temp/bin:$PATH"

cat >"$temp/bin/aws" <<'PY'
#!/usr/bin/env python3
import os
from pathlib import Path
import shutil
import sys

args = sys.argv[1:]
root = Path(os.environ["FAKE_S3_ROOT"])

def local_path(uri):
    return root / uri.removeprefix("s3://")

if os.environ.get("FAIL_AWS_LIST") and args[:2] == ["s3api", "list-objects-v2"]:
    print("An error occurred (403) when calling ListObjectsV2", file=sys.stderr)
    raise SystemExit(1)
if args[:2] == ["s3api", "list-objects-v2"]:
    bucket = args[args.index("--bucket") + 1]
    key = args[args.index("--prefix") + 1]
    if (root / bucket / key).exists():
        print(key)
    else:
        print("None")
    raise SystemExit(0)
if args[:2] == ["s3", "cp"]:
    source, destination = args[2], args[3]
    if os.environ.get("FAIL_AWS_UPLOAD") and source != "-" and not source.startswith("s3://"):
        print("simulated upload failure", file=sys.stderr)
        raise SystemExit(1)
    src = local_path(source) if source.startswith("s3://") else Path(source)
    dst = local_path(destination) if destination.startswith("s3://") else Path(destination)
    if source == "-":
        sys.stdout.write(src.read_text())
    elif destination == "-":
        sys.stdout.write(src.read_text())
    elif source.startswith("s3://") and not src.exists():
        print("missing object", file=sys.stderr)
        raise SystemExit(1)
    else:
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
    raise SystemExit(0)
print("unsupported fake aws command: " + repr(args), file=sys.stderr)
raise SystemExit(2)
PY
chmod +x "$temp/bin/aws"

run_worker() {
  local base=$1
  shift
  env S3_BASE="s3://bucket/$base" \
    SHARD_CMD="printf 'depth 8 leaves 1 simplices 1 maxRays 129 maxRaySum 140 time 1s\\nweighted_leaves 1\\nexact time 1s vol = 1/1\\nc = 3/7\\n' # {shard_id}" \
    BUILD_SHA=test "$@" bash "$worker"
}

# Custom count keys are accepted, as are whole-number GMP rational outputs.
env S3_BASE=s3://bucket/prefix/custom SHARD_ID=0 SHARD_COUNT_KEY=custom_count \
  SHARD_CMD="printf 'custom_count 2\\nexact time 1s vol = 1\\nc = 3\\n' # {shard_id}" \
  PATH="$PATH" bash "$worker" >/dev/null
test -s "$FAKE_S3_ROOT/bucket/prefix/custom/shards/shard-00000.out"

run_worker prefix/run SHARD_ID=7 >/dev/null
test -s "$FAKE_S3_ROOT/bucket/prefix/run/shards/shard-00007.out"
test -s "$FAKE_S3_ROOT/bucket/prefix/run/shards/shard-00007.log"
test -s "$FAKE_S3_ROOT/bucket/prefix/run/shards/shard-00007.sha256"

# An intact remote shard must skip execution, even if the command would fail.
env S3_BASE=s3://bucket/prefix/run SHARD_ID=7 SHARD_CMD='exit 9 # {shard_id}' PATH="$PATH" bash "$worker" |
  grep -q 'already verified'

# A checksum-valid but malformed result must be recomputed, not treated as complete.
out="$FAKE_S3_ROOT/bucket/prefix/run/shards/shard-00007.out"
sha="$FAKE_S3_ROOT/bucket/prefix/run/shards/shard-00007.sha256"
printf 'weighted_leaves 1\nexact time 1s vol = 1/1 trailing\nc = 3/7\n' >"$out"
sha256sum "$out" >"$sha"
run_worker prefix/run SHARD_ID=7 >/dev/null
! grep -q 'trailing' "$out"
sed -i 's/vol = 1\/1/vol = 1\/0/' "$out"
sha256sum "$out" >"$sha"
run_worker prefix/run SHARD_ID=7 >/dev/null
grep -q 'vol = 1/1$' "$out"

set +e
run_worker prefix/forced SHARD_ID=3 FAIL_SHARDS=3 >/dev/null 2>&1
forced_status=$?
set -e
test "$forced_status" -eq 1
test -s "$FAKE_S3_ROOT/bucket/prefix/forced/shards/shard-00003.log"
run_worker prefix/forced SHARD_ID=3 >/dev/null
test "$(grep -c '^# shard=' "$FAKE_S3_ROOT/bucket/prefix/forced/shards/shard-00003.log")" -eq 2

printf '7\n' >"$FAKE_S3_ROOT/bucket/prefix/retry-list.txt"
env S3_BASE=s3://bucket/prefix/retry-run SHARD_LIST=s3://bucket/prefix/retry-list.txt \
  AWS_BATCH_JOB_ARRAY_INDEX=0 \
  SHARD_CMD="printf 'depth 8 leaves 1 simplices 1 maxRays 129 maxRaySum 140 time 1s\\nweighted_leaves 1\\nexact time 1s vol = 1/1\\nc = 3/7\\n' # {shard_id}" \
  PATH="$PATH" bash "$worker" >/dev/null
test -s "$FAKE_S3_ROOT/bucket/prefix/retry-run/shards/shard-00007.out"

set +e
env S3_BASE=s3://bucket/prefix/fail SHARD_ID=1 SHARD_CMD='true # {shard_id}' \
  FAIL_AWS_LIST=1 PATH="$PATH" bash "$worker" >/dev/null 2>&1
infra_status=$?
set -e
test "$infra_status" -eq 2

set +e
env S3_BASE=s3://bucket/prefix/upload-fail SHARD_ID=2 \
  SHARD_CMD="printf 'depth 8 leaves 1 simplices 1 maxRays 129 maxRaySum 140 time 1s\\nweighted_leaves 1\\nexact time 1s vol = 1/1\\nc = 3/7\\n' # {shard_id}" \
  FAIL_AWS_UPLOAD=1 PATH="$PATH" bash "$worker" >/dev/null 2>&1
upload_status=$?
set -e
test "$upload_status" -eq 2
