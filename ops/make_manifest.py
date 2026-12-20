#!/usr/bin/env python3
"""Create a versioned manifest for an independent shard run."""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import re
import subprocess
from pathlib import Path


def build_manifest(
    run_id: str,
    n_shards: int,
    build_sha: str,
    image: str,
    command_template: str,
    seed_base: int,
    expected_count: int | None,
    count_key: str = "weighted_leaves",
) -> dict[str, object]:
    if len(run_id) > 64 or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", run_id):
        raise ValueError("run_id must be at most 64 letters, digits, dots, underscores, or hyphens")
    if not 1 <= n_shards <= 10000:
        raise ValueError("n_shards must be in the AWS Batch array-job range 1..10000")
    if expected_count is not None and expected_count < 0:
        raise ValueError("expected_count must not be negative")
    if not build_sha:
        raise ValueError("build_sha must not be empty")
    if "{shard_id}" not in command_template:
        raise ValueError("command_template must contain {shard_id}")
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", count_key):
        raise ValueError("count_key must be a valid metric name")

    manifest: dict[str, object] = {
        "schema_version": 1,
        "run_id": run_id,
        "build_sha": build_sha,
        "image": image,
        "command_template": command_template,
        "count_key": count_key,
        "n_shards": n_shards,
        "created_at": datetime.now(timezone.utc).isoformat(),
        "shards": [
            {
                "shard_id": shard_id,
                "seed": seed_base + shard_id,
                "status": "pending",
                "attempts": 0,
                "sha256": None,
            }
            for shard_id in range(n_shards)
        ],
    }
    if expected_count is not None:
        manifest["expected_count"] = expected_count
    return manifest


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--n-shards", required=True, type=int)
    parser.add_argument("--build-sha", required=True)
    parser.add_argument("--image", default="")
    parser.add_argument("--command-template", required=True)
    parser.add_argument("--seed-base", type=int, default=0)
    parser.add_argument("--expected-count", type=int)
    parser.add_argument("--count-key", default="weighted_leaves")
    parser.add_argument("--output", type=Path, default=Path("manifest.json"))
    parser.add_argument("--upload", help="Optional S3 URI to upload the generated manifest")
    args = parser.parse_args()

    try:
        manifest = build_manifest(
            args.run_id,
            args.n_shards,
            args.build_sha,
            args.image,
            args.command_template,
            args.seed_base,
            args.expected_count,
            args.count_key,
        )
    except ValueError as exc:
        parser.error(str(exc))

    args.output.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    if args.upload:
        try:
            subprocess.run(
                ["aws", "s3", "cp", str(args.output), args.upload],
                check=True,
            )
        except (OSError, subprocess.CalledProcessError) as exc:
            parser.exit(2, f"manifest upload failed: {exc}\n")
    print(args.output)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
