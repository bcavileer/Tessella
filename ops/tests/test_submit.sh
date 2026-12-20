#!/usr/bin/env bash
set -Eeuo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
mkdir -p "$temp/bin"
cat >"$temp/bin/aws" <<'PY'
#!/usr/bin/env python3
import json
import os
import sys
from pathlib import Path

args = sys.argv[1:]
if args[:2] == ["s3", "cp"]:
    sys.stdout.write(os.environ["RETRY_LIST"])
elif args[:2] == ["batch", "submit-job"]:
    request_path = args[args.index("--cli-input-json") + 1].removeprefix("file://")
    print(json.dumps(json.load(open(request_path, encoding="utf-8"))))
else:
    raise SystemExit(f"unsupported fake aws call: {args}")
PY
chmod +x "$temp/bin/aws"
export PATH="$temp/bin:$PATH"
export JOB_QUEUE=queue JOB_DEFINITION=definition
export S3_BASE=s3://bucket/prefix/run
export SHARD_CMD='echo {shard_id}'

one=$(RETRY_LIST=$'7\n' "$root/ops/aws/submit.sh" retry s3://bucket/prefix/run/retries/one.txt)
python3 -c 'import json,sys; d=json.loads(sys.argv[1]); assert "arrayProperties" not in d; e={x["name"]:x["value"] for x in d["containerOverrides"]["environment"]}; assert e["SHARD_LIST"].endswith("/one.txt"); assert "SHARD_VALIDATE_CMD" not in e' "$one"

custom=$(SHARD_VALIDATE_CMD='test -s "$SHARD_OUT"' SHARD_COUNT_KEY=custom_count "$root/ops/aws/submit.sh" full 1)
python3 -c 'import json,sys; d=json.loads(sys.argv[1]); e={x["name"]:x["value"] for x in d["containerOverrides"]["environment"]}; assert e["SHARD_VALIDATE_CMD"] == "test -s \"$SHARD_OUT\""; assert e["SHARD_COUNT_KEY"] == "custom_count"' "$custom"

many=$(RETRY_LIST=$'7\n8\n' "$root/ops/aws/submit.sh" retry s3://bucket/prefix/run/retries/many.txt)
python3 -c 'import json,sys; d=json.loads(sys.argv[1]); assert d["arrayProperties"] == {"size": 2}' "$many"

smoke=$("$root/ops/aws/submit.sh" smoke 20)
python3 -c 'import json,sys; d=json.loads(sys.argv[1]); assert d["arrayProperties"] == {"size": 20}; e={x["name"]:x["value"] for x in d["containerOverrides"]["environment"]}; assert e["FAIL_SHARDS"] == "3"' "$smoke"
