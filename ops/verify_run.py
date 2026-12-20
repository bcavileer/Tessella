#!/usr/bin/env python3
"""Audit shard checksums and run exact merge/count gates for a shard run."""

from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import shlex
import statistics
import subprocess
import sys
import tempfile
from typing import Any
import uuid


METRIC_RE = re.compile(r"^([A-Za-z_][A-Za-z_0-9]*)\s+(-?\d+)\s*$", re.MULTILINE)
WALL_RE = re.compile(r"^# wall=(\d+)\s*$", re.MULTILINE)


def shard_name(shard_id: int) -> str:
    return f"shard-{shard_id:05d}"


def checksum(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def parse_exact_output(text: str, count_key: str = "weighted_leaves") -> tuple[Fraction, Fraction, int]:
    rational = r"(-?\d+)(?:/(\d+))?"
    vol_matches = re.findall(
        rf"^exact time \S+[ \t]+vol = {rational}$", text, re.MULTILINE
    )
    c_matches = re.findall(rf"^c = {rational}$", text, re.MULTILINE)
    count_matches = re.findall(rf"^{re.escape(count_key)} (\d+)$", text, re.MULTILINE)
    if len(vol_matches) != 1 or len(c_matches) != 1 or len(count_matches) != 1:
        raise ValueError("output must contain exactly one complete vol, c, and count line")
    if any(denominator == "0" for _, denominator in (vol_matches[0], c_matches[0]) if denominator):
        raise ValueError("rational denominator must be nonzero")
    volume = Fraction(int(vol_matches[0][0]), int(vol_matches[0][1] or "1"))
    c_value = Fraction(int(c_matches[0][0]), int(c_matches[0][1] or "1"))
    return volume, c_value, int(count_matches[0])


def audit_shards(
    shard_dir: Path,
    n_shards: int,
    strict_contract: bool = True,
    count_key: str = "weighted_leaves",
) -> tuple[list[dict[str, Any]], list[Path]]:
    records: list[dict[str, Any]] = []
    valid_outputs: list[Path] = []
    for shard_id in range(n_shards):
        name = shard_name(shard_id)
        out_path = shard_dir / f"{name}.out"
        sha_path = shard_dir / f"{name}.sha256"
        log_path = shard_dir / f"{name}.log"
        status = "ok"
        digest: str | None = None
        out_text = ""
        if not out_path.is_file() or not sha_path.is_file():
            status = "missing"
        else:
            digest = checksum(out_path)
            try:
                sha_parts = sha_path.read_text(encoding="utf-8").split(maxsplit=1)
            except UnicodeDecodeError:
                status = "corrupt"
            else:
                expected = sha_parts[0] if sha_parts else ""
                if not re.fullmatch(r"[a-fA-F0-9]{64}", expected) or digest.lower() != expected.lower():
                    status = "corrupt"
                else:
                    try:
                        out_text = out_path.read_text(encoding="utf-8")
                        if strict_contract:
                            parse_exact_output(out_text, count_key)
                        elif not out_text.strip():
                            raise ValueError("output is empty")
                    except (UnicodeDecodeError, ValueError):
                        status = "incomplete"
                    else:
                        valid_outputs.append(out_path)

        log_text = log_path.read_text(encoding="utf-8", errors="replace") if log_path.is_file() else ""
        attempt_headers = re.findall(r"^# shard=\d+ attempt=\d+", log_text, re.MULTILINE)
        wall_matches = WALL_RE.findall(log_text)
        metrics = {key: int(value) for key, value in METRIC_RE.findall(out_text)}
        for key in ("maxRays", "maxRaySum"):
            match = re.search(rf"\b{key}\s+(\d+)", out_text)
            if match:
                metrics[key] = int(match.group(1))
        records.append(
            {
                "shard_id": shard_id,
                "status": status,
                "sha256": digest if status == "ok" else None,
                "attempts": len(attempt_headers) if attempt_headers else None,
                "wall_seconds": int(wall_matches[-1]) if wall_matches else None,
                "metrics": metrics,
            }
        )
    return records, valid_outputs


def exact_gates(
    outputs: list[Path],
    count_key: str | None,
    expected_count: int | None,
) -> dict[str, Any]:
    total_vol = Fraction(0)
    total_c = Fraction(0)
    total_count = 0
    metrics: dict[str, int] = {}
    for path in outputs:
        text = path.read_text(encoding="utf-8")
        try:
            volume, c_value, shard_count = parse_exact_output(text, count_key or "weighted_leaves")
        except ValueError as exc:
            raise ValueError(f"{path}: {exc}") from exc
        total_vol += volume
        total_c += c_value
        if expected_count is not None:
            total_count += shard_count
        for key, value in METRIC_RE.findall(text):
            number = int(value)
            metrics[key] = max(metrics.get(key, number), number) if key in ("maxRays", "maxRaySum") else metrics.get(key, 0) + number
        for key in ("maxRays", "maxRaySum"):
            match = re.search(rf"\b{key}\s+(\d+)", text)
            if match:
                number = int(match.group(1))
                metrics[key] = max(metrics.get(key, number), number)
    result: dict[str, Any] = {
        "volume_sum": str(total_vol),
        "c_sum": str(total_c),
        "volume_is_one": total_vol == 1,
        "count_key": count_key,
        "count_sum": total_count if expected_count is not None else None,
        "expected_count": expected_count,
        "count_matches": total_count == expected_count if expected_count is not None else None,
        "metrics": metrics,
    }
    return result


def run_command(command: str, outputs: list[Path], label: str) -> str:
    argv = shlex.split(command)
    expanded: list[str] = []
    for token in argv:
        if token == "{outs}":
            expanded.extend(str(path) for path in outputs)
        else:
            expanded.append(token)
    if not expanded:
        raise ValueError(f"{label} command must not be empty")
    completed = subprocess.run(expanded, check=False, text=True, capture_output=True)
    if completed.stdout:
        print(completed.stdout, end="")
    if completed.stderr:
        print(completed.stderr, end="", file=sys.stderr)
    if completed.returncode:
        raise RuntimeError(f"{label} command exited {completed.returncode}")
    return completed.stdout


def percentile(values: list[int], quantile: float) -> float | None:
    if not values:
        return None
    return float(statistics.quantiles(values, n=100, method="inclusive")[int(quantile * 100) - 1]) if len(values) > 1 else float(values[0])


def aws_upload(path: Path, destination: str) -> None:
    subprocess.run(["aws", "s3", "cp", str(path), destination, "--only-show-errors"], check=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--s3-base", required=True, help="s3://bucket/prefix/run_id")
    parser.add_argument("--n-shards", type=int)
    parser.add_argument("--manifest", type=Path, help="Local manifest.json")
    parser.add_argument("--local-dir", type=Path, help="Use this local shards/ directory instead of S3 sync")
    parser.add_argument("--output-dir", type=Path, default=Path("."))
    parser.add_argument("--count-key")
    parser.add_argument("--expected-count", type=int)
    parser.add_argument("--merge-cmd", help="Optional argv command; use {outs} for the output paths")
    parser.add_argument("--gate-cmd", help="Optional additional argv gate command; use {outs}")
    parser.add_argument("--skip-exact-gates", action="store_true")
    parser.add_argument("--upload-results", action="store_true")
    args = parser.parse_args()

    if not args.s3_base.startswith("s3://"):
        parser.error("--s3-base must be an s3:// URI")
    if args.skip_exact_gates and not args.gate_cmd:
        parser.error("--skip-exact-gates requires a custom --gate-cmd")

    manifest: dict[str, Any] = {}
    if args.manifest:
        try:
            manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            parser.error(f"could not read manifest: {exc}")
        base_run_id = args.s3_base.rstrip("/").split("/")[-1]
        if manifest.get("run_id") and manifest["run_id"] != base_run_id:
            parser.error("manifest run_id does not match the final component of --s3-base")
        if args.n_shards and manifest.get("n_shards") != args.n_shards:
            parser.error("--n-shards does not match manifest n_shards")
    n_shards = args.n_shards or manifest.get("n_shards")
    if not isinstance(n_shards, int) or n_shards < 1:
        parser.error("provide a positive --n-shards or a manifest containing n_shards")
    expected_count = args.expected_count
    if expected_count is None:
        expected_count = manifest.get("expected_count")
    count_key = args.count_key or manifest.get("count_key", "weighted_leaves")
    if not isinstance(count_key, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", count_key):
        parser.error("count key must be a valid metric name")

    args.output_dir.mkdir(parents=True, exist_ok=True)
    temp_dir: tempfile.TemporaryDirectory[str] | None = None
    if args.local_dir:
        shard_dir = args.local_dir
    else:
        temp_dir = tempfile.TemporaryDirectory(prefix="shard-audit-")
        shard_dir = Path(temp_dir.name)
        try:
            subprocess.run(
                ["aws", "s3", "sync", f"{args.s3_base.rstrip('/')}/shards/", str(shard_dir), "--only-show-errors"],
                check=True,
            )
        except (OSError, subprocess.CalledProcessError) as exc:
            parser.exit(2, f"S3 shard download failed: {exc}\n")

    try:
        audit_id = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ") + "-" + uuid.uuid4().hex[:8]
        retry_uri = f"{args.s3_base.rstrip('/')}/retries/retry-{audit_id}.txt"
        result_prefix = f"{args.s3_base.rstrip('/')}/result/audits/{audit_id}"
        records, outputs = audit_shards(
            shard_dir,
            n_shards,
            strict_contract=not args.skip_exact_gates,
            count_key=count_key,
        )
        statuses = Counter(record["status"] for record in records)
        retry_ids = [record["shard_id"] for record in records if record["status"] != "ok"]
        report: dict[str, Any] = {
            "run_id": manifest.get("run_id"),
            "s3_base": args.s3_base.rstrip("/"),
            "audit_id": audit_id,
            "result_prefix": result_prefix,
            "n_shards": n_shards,
            "audited_at": datetime.now(timezone.utc).isoformat(),
            "status_counts": dict(statuses),
            "retry_shards": retry_ids,
            "wall_seconds": {
                "p50": percentile([r["wall_seconds"] for r in records if r["wall_seconds"] is not None], 0.50),
                "p95": percentile([r["wall_seconds"] for r in records if r["wall_seconds"] is not None], 0.95),
                "max": max((r["wall_seconds"] for r in records if r["wall_seconds"] is not None), default=None),
            },
            "shards": records,
        }

        if args.manifest:
            by_id = {record["shard_id"]: record for record in records}
            for entry in manifest.get("shards", []):
                result = by_id.get(entry.get("shard_id"))
                if result:
                    entry["status"] = result["status"]
                    entry["sha256"] = result["sha256"]
                    if result["attempts"] is not None:
                        entry["attempts"] = result["attempts"]
            manifest_path = args.output_dir / "manifest.json"
            manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
            report["manifest_path"] = str(manifest_path)

        retry_path = args.output_dir / "retry.txt"
        retry_path.write_text("".join(f"{shard_id}\n" for shard_id in retry_ids), encoding="utf-8")
        report["retry_path"] = str(retry_path)

        if retry_ids:
            report["merge_gates"] = {"status": "not_run", "reason": "one or more shards are missing or invalid"}
        else:
            gates: dict[str, Any] = {}
            try:
                if not args.skip_exact_gates:
                    gates = exact_gates(outputs, count_key, expected_count)
                    gates["exact_gates_passed"] = gates["volume_is_one"] and (
                        gates["count_matches"] is not False
                    )
                if args.merge_cmd:
                    gates["merge_stdout"] = run_command(args.merge_cmd, outputs, "merge")
                if args.gate_cmd:
                    run_command(args.gate_cmd, outputs, "gate")
                    gates["custom_gate_passed"] = True
                gates.setdefault("exact_gates_passed", None if args.skip_exact_gates else True)
                gate_passed = gates["exact_gates_passed"] is not False and (
                    not args.gate_cmd or gates.get("custom_gate_passed") is True
                )
                gates["status"] = "passed" if gate_passed else "failed"
            except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as exc:
                gates.update(status="failed", error=str(exc))
                gate_passed = False
            report["merge_gates"] = gates
            if gate_passed:
                merge_path = args.output_dir / f"merge-{audit_id}.txt"
                merge_path.write_text(
                    f"volume_sum = {gates.get('volume_sum', 'not checked')}\n"
                    f"c_sum = {gates.get('c_sum', 'not checked')}\n",
                    encoding="utf-8",
                )
                report["merge_path"] = str(merge_path)

        summary_path = args.output_dir / "summary.json"
        summary_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        if args.upload_results:
            try:
                aws_upload(retry_path, retry_uri)
                report["retry_uri"] = retry_uri
                summary_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
                aws_upload(summary_path, f"{result_prefix}/summary.json")
                if args.manifest:
                    aws_upload(args.output_dir / "manifest.json", f"{args.s3_base.rstrip('/')}/manifest.json")
                if report.get("merge_gates", {}).get("status") == "passed":
                    aws_upload(Path(report["merge_path"]), f"{result_prefix}/merge.txt")
            except (OSError, subprocess.CalledProcessError) as exc:
                parser.exit(2, f"result upload failed: {exc}\n")
        print(json.dumps({key: report[key] for key in ("status_counts", "retry_shards", "merge_gates")}, indent=2))

        if retry_ids:
            if args.upload_results:
                print(f"Retry array submission: ops/aws/submit.sh retry {retry_uri}")
            else:
                print(
                    f"Retry array submission: aws s3 cp {shlex.quote(str(retry_path))} "
                    f"{shlex.quote(retry_uri)} && ops/aws/submit.sh retry {shlex.quote(retry_uri)}"
                )
            return 1
        gates = report.get("merge_gates", {})
        if gates.get("status") == "failed":
            return 1
        return 0
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as exc:
        parser.exit(2, f"verification failed: {exc}\n")
    finally:
        if temp_dir is not None:
            temp_dir.cleanup()


if __name__ == "__main__":
    raise SystemExit(main())
