#!/usr/bin/env python3
"""Stand-in for the aws CLI in ops tests and rehearsals.

S3 calls go to the real CLI named by REAL_AWS, which the S3Mock harness points
at a local S3Mock server. Any other call is appended to $FAKE_AWS_ROOT/calls.jsonl
and answered from $FAKE_AWS_ROOT/responses/<service>.<operation>.json, or with
"{}" when no response is stored. FAKE_AWS_FAIL is a comma-separated list of
operations to fail, such as "s3.upload,s3api.list-objects-v2,batch.submit-job".
"""

from __future__ import annotations

import json
import os
import sys
from pathlib import Path


def operation(args: list[str]) -> str:
    if args[:2] == ["s3", "cp"]:
        source, destination = args[2], args[3]
        if destination.startswith("s3://") and not source.startswith("s3://"):
            return "s3.upload"
        if source.startswith("s3://") and not destination.startswith("s3://"):
            return "s3.download"
        return "s3.copy"
    return ".".join(args[:2])


def main() -> None:
    args = sys.argv[1:]
    if len(args) < 2:
        print(f"fake aws: unsupported call {args}", file=sys.stderr)
        raise SystemExit(2)
    name = operation(args)
    if name in os.environ.get("FAKE_AWS_FAIL", "").split(","):
        print(f"fake aws: simulated {name} failure", file=sys.stderr)
        raise SystemExit(1)
    if args[0] in {"s3", "s3api"}:
        real = os.environ["REAL_AWS"]
        os.execv(real, [real, *args])

    root = Path(os.environ["FAKE_AWS_ROOT"])
    root.mkdir(parents=True, exist_ok=True)
    with (root / "calls.jsonl").open("a", encoding="utf-8") as calls:
        calls.write(json.dumps(args) + "\n")
    response = root / "responses" / f"{args[0]}.{args[1]}.json"
    sys.stdout.write(response.read_text(encoding="utf-8") if response.is_file() else "{}\n")


if __name__ == "__main__":
    main()
