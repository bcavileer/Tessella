#!/usr/bin/env python3
"""Audit a run's shards against its manifest and run the workload's gate.

The manifest at <s3-base>/manifest.json is written once by `run.py deploy` and
never changed. Each audit writes only under result/audits/<audit-id>/ and
retries/retry-<audit-id>.txt, so earlier audits and retry lists stay intact.

Exit status: 0 when every shard is valid and the gate passes, 1 when the audit
fails, 2 when the audit itself could not run.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import secrets
import shlex
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

REQUIRED = ("run_id", "build_sha", "shard_count", "command", "validator", "gate")


class AuditError(Exception):
    """The audit could not run; nothing was judged."""


def shard_name(shard_id: int) -> str:
    return f"shard-{shard_id:05d}"


def new_audit_id() -> str:
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    return f"{stamp}-{secrets.token_hex(3)}"


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def check_manifest(manifest: dict[str, Any]) -> None:
    missing = [key for key in REQUIRED if not manifest.get(key)]
    if missing:
        raise AuditError(f"manifest is missing {', '.join(missing)}")
    count = manifest["shard_count"]
    if not isinstance(count, int) or not 1 <= count <= 10000:
        raise AuditError("manifest shard_count must be in 1..10000")


def expected_provenance(manifest: dict[str, Any], shard_id: int) -> tuple[str, str]:
    """The build and command a shard must carry; repairs record other sources."""
    repaired = manifest.get("repair", {}).get("copied", {}).get(str(shard_id))
    if repaired:
        return repaired["build_sha"], repaired["command"]
    return manifest["build_sha"], manifest["command"].replace("{shard_id}", str(shard_id))


def run_validator(command: str, output: Path) -> tuple[bool, str]:
    result = subprocess.run(
        ["bash", "-c", command],
        env={**os.environ, "SHARD_OUT": str(output)},
        capture_output=True,
        text=True,
        check=False,
    )
    return result.returncode == 0, (result.stdout + result.stderr).strip()


def audit_shard(manifest: dict[str, Any], shard_dir: Path, shard_id: int) -> dict[str, Any]:
    name = shard_name(shard_id)
    output = shard_dir / f"{name}.out"
    meta_path = shard_dir / f"{name}.meta.json"
    record: dict[str, Any] = {"shard_id": shard_id, "shard": name, "valid": False, "reasons": []}
    reasons: list[str] = record["reasons"]
    if not output.is_file() or not meta_path.is_file():
        reasons.append("missing")
        return record
    try:
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        if not isinstance(meta, dict):
            raise ValueError("not an object")
    except (UnicodeDecodeError, ValueError) as error:
        reasons.append(f"unreadable metadata: {error}")
        return record

    build_sha, command = expected_provenance(manifest, shard_id)
    if meta.get("sha256") != sha256(output):
        reasons.append("checksum mismatch")
    if meta.get("build_sha") != build_sha:
        reasons.append(f"build {meta.get('build_sha')} != {build_sha}")
    if meta.get("command") != command:
        reasons.append("command differs from manifest")
    valid, messages = run_validator(manifest["validator"], output)
    if not valid:
        reasons.append("validator rejected output")
    if messages:
        record["validator_messages"] = messages
    record["valid"] = not reasons
    return record


def gate_argv(gate: str, outputs: list[Path], result_dir: Path) -> list[str]:
    argv: list[str] = []
    for token in shlex.split(gate):
        if token == "{outs}":
            argv.extend(str(path) for path in outputs)
        else:
            argv.append(token.replace("{result_dir}", str(result_dir)))
    return argv


def run_gate(gate: str, outputs: list[Path], result_dir: Path) -> dict[str, Any]:
    result_dir.mkdir(parents=True, exist_ok=True)
    try:
        completed = subprocess.run(
            gate_argv(gate, outputs, result_dir), capture_output=True, text=True, check=False
        )
    except OSError as error:
        return {"status": "failed", "exit_code": None, "error": str(error)}
    (result_dir / "gate.stdout").write_text(completed.stdout, encoding="utf-8")
    (result_dir / "gate.stderr").write_text(completed.stderr, encoding="utf-8")
    return {
        "status": "passed" if completed.returncode == 0 else "failed",
        "exit_code": completed.returncode,
    }


def audit(
    manifest: dict[str, Any], shard_dir: Path, report_dir: Path, audit_id: str
) -> dict[str, Any]:
    """Judge every shard and, if all are valid, run the gate into report_dir/gate."""
    check_manifest(manifest)
    records = [audit_shard(manifest, shard_dir, i) for i in range(manifest["shard_count"])]
    retry = [record["shard_id"] for record in records if not record["valid"]]
    gate: dict[str, Any] = {"status": "not_run"}
    if not retry:
        outputs = [shard_dir / f"{shard_name(i)}.out" for i in range(manifest["shard_count"])]
        gate_dir = report_dir / "gate"
        gate = run_gate(manifest["gate"], outputs, gate_dir)
        if gate["status"] == "failed":
            gate_dir.rename(report_dir / "failed")
    passed = not retry and gate["status"] == "passed"
    return {
        "run_id": manifest["run_id"],
        "audit_id": audit_id,
        "build_sha": manifest["build_sha"],
        "shard_count": manifest["shard_count"],
        "valid_shards": len(records) - len(retry),
        "retry_shards": retry,
        "gate": gate,
        "status": "passed" if passed else "failed",
        "shards": records,
    }


def aws(*args: str) -> None:
    try:
        subprocess.run(["aws", *args, "--only-show-errors"], check=True)
    except (OSError, subprocess.CalledProcessError) as error:
        raise AuditError(f"aws {' '.join(args[:2])} failed: {error}") from error


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--s3-base", default=os.environ.get("S3_BASE"),
                        help="s3://bucket/runs/<run>; defaults to $S3_BASE")
    parser.add_argument("--audit-id", default=new_audit_id())
    args = parser.parse_args()
    if not args.s3_base or not args.s3_base.startswith("s3://"):
        parser.error("--s3-base or S3_BASE must be an s3:// URI")
    base = args.s3_base.rstrip("/")

    with tempfile.TemporaryDirectory(prefix="tessella-audit-") as temp:
        root = Path(temp)
        aws("s3", "cp", f"{base}/manifest.json", str(root / "manifest.json"))
        try:
            manifest = json.loads((root / "manifest.json").read_text(encoding="utf-8"))
        except (UnicodeDecodeError, ValueError) as error:
            raise AuditError(f"manifest is not JSON: {error}") from error
        shards = root / "shards"
        shards.mkdir()
        aws("s3", "sync", f"{base}/shards/", str(shards))
        report = root / "report"
        report.mkdir()
        summary = audit(manifest, shards, report, args.audit_id)

        retry_file = root / f"retry-{args.audit_id}.txt"
        retry_file.write_text("".join(f"{i}\n" for i in summary["retry_shards"]), encoding="utf-8")
        summary["retry_list"] = f"{base}/retries/{retry_file.name}"
        (report / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        aws("s3", "cp", str(retry_file), summary["retry_list"])
        aws("s3", "sync", str(report), f"{base}/result/audits/{args.audit_id}/")

    bad = summary["retry_shards"]
    print(f"audit {args.audit_id}: {summary['status']}; "
          f"{summary['valid_shards']}/{summary['shard_count']} shards valid; "
          f"gate {summary['gate']['status']}")
    if bad:
        print(f"retry list: {summary['retry_list']} ({len(bad)} shards)")
    return 0 if summary["status"] == "passed" else 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except AuditError as error:
        print(f"verify_run: {error}", file=sys.stderr)
        raise SystemExit(2) from error
