from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from ops.make_manifest import build_manifest
from ops.verify_run import audit_shards, exact_gates


def write_shard(
    directory: Path,
    shard_id: int,
    volume: str,
    count: int,
    count_key: str = "weighted_leaves",
) -> Path:
    name = f"shard-{shard_id:05d}"
    output = directory / f"{name}.out"
    output.write_text(
        "depth 8 leaves 1 simplices 1 maxRays 129 maxRaySum 140 time 1s\n"
        f"{count_key} {count}\nexact time 1s  vol = "
        f"{volume}\nDET_FALLBACKS 0\nc = 3/7\n",
        encoding="utf-8",
    )
    digest = hashlib.sha256(output.read_bytes()).hexdigest()
    (directory / f"{name}.sha256").write_text(f"{digest}  {name}.out\n", encoding="utf-8")
    (directory / f"{name}.log").write_text("# shard=0 attempt=1\n# wall=4\n", encoding="utf-8")
    return output


class ManifestTests(unittest.TestCase):
    def test_build_manifest_has_one_record_per_shard(self) -> None:
        manifest = build_manifest(
            "test-run", 3, "abc123", "image@sha256:beef", "./worker {shard_id}", 40, 100
        )
        self.assertEqual(manifest["expected_count"], 100)
        self.assertEqual(
            [(s["shard_id"], s["seed"], s["status"], s["attempts"], s["sha256"]) for s in manifest["shards"]],
            [(0, 40, "pending", 0, None), (1, 41, "pending", 0, None), (2, 42, "pending", 0, None)],
        )

    def test_build_manifest_preserves_custom_count_key_with_expected_count(self) -> None:
        manifest = build_manifest(
            "test-run", 1, "abc123", "", "./worker {shard_id}", 0,
            expected_count=5, count_key="custom_count",
        )
        self.assertEqual(manifest["count_key"], "custom_count")
        self.assertEqual(manifest["expected_count"], 5)

    def test_run_id_rejects_path_separators(self) -> None:
        with self.assertRaisesRegex(ValueError, "run_id"):
            build_manifest("../outside", 1, "abc", "", "worker {shard_id}", 0, None)


class AuditTests(unittest.TestCase):
    def test_custom_count_key_is_used_during_initial_audit(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            shard_dir = Path(temp)
            output = write_shard(shard_dir, 0, "1", 5, "custom_count")
            records, outputs = audit_shards(shard_dir, 1, count_key="custom_count")
            self.assertEqual(records[0]["status"], "ok")
            self.assertEqual(outputs, [output])
            self.assertTrue(exact_gates(outputs, "custom_count", 5)["count_matches"])

    def test_invalid_utf8_sidecar_and_output_become_retryable(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            shard_dir = Path(temp)
            write_shard(shard_dir, 0, "1/1", 1)
            (shard_dir / "shard-00000.sha256").write_bytes(b"\xff\xfe")
            records, outputs = audit_shards(shard_dir, 1)
            self.assertEqual(records[0]["status"], "corrupt")
            self.assertEqual(outputs, [])

            write_shard(shard_dir, 0, "1/1", 1)
            output = shard_dir / "shard-00000.out"
            output.write_bytes(output.read_bytes() + b"\xff")
            (shard_dir / "shard-00000.sha256").write_text(
                hashlib.sha256(output.read_bytes()).hexdigest(), encoding="utf-8"
            )
            records, outputs = audit_shards(shard_dir, 1)
            self.assertEqual(records[0]["status"], "incomplete")
            self.assertEqual(outputs, [])

    def test_cli_writes_retry_list_for_invalid_utf8_checksum(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            shards = root / "shards"
            shards.mkdir()
            write_shard(shards, 0, "1/1", 1)
            (shards / "shard-00000.sha256").write_bytes(b"\xff")
            result = subprocess.run(
                [
                    sys.executable,
                    "ops/verify_run.py",
                    "--s3-base",
                    "s3://example/prefix/run",
                    "--n-shards",
                    "1",
                    "--local-dir",
                    str(shards),
                    "--output-dir",
                    str(root / "report"),
                ],
                check=False,
                capture_output=True,
                text=True,
            )
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertEqual((root / "report/retry.txt").read_text(), "0\n")
            summary = json.loads((root / "report/summary.json").read_text())
            self.assertEqual(summary["status_counts"], {"corrupt": 1})

    def test_cli_custom_count_key_and_failed_gate_emit_summary(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            shards = root / "shards"
            shards.mkdir()
            write_shard(shards, 0, "1", 5, "custom_count")
            result = subprocess.run(
                [
                    sys.executable,
                    "ops/verify_run.py",
                    "--s3-base",
                    "s3://example/prefix/run",
                    "--n-shards",
                    "1",
                    "--count-key",
                    "custom_count",
                    "--expected-count",
                    "5",
                    "--local-dir",
                    str(shards),
                    "--output-dir",
                    str(root / "report"),
                    "--gate-cmd",
                    "false {outs}",
                ],
                check=False,
                capture_output=True,
                text=True,
            )
            self.assertEqual(result.returncode, 1)
            summary = json.loads((root / "report/summary.json").read_text())
            self.assertEqual(summary["status_counts"], {"ok": 1})
            self.assertEqual(summary["merge_gates"]["status"], "failed")
            self.assertTrue(summary["merge_gates"]["count_matches"])

    def test_checksum_audit_and_exact_gates(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            shard_dir = Path(temp)
            first = write_shard(shard_dir, 0, "1/3", 3)
            second = write_shard(shard_dir, 1, "2/3", 4)
            with (shard_dir / "shard-00000.log").open("a", encoding="utf-8") as log:
                log.write("# shard=0 attempt=1 host=retry start=now\n")
            records, outputs = audit_shards(shard_dir, 2)
            gates = exact_gates(outputs, "weighted_leaves", 7)
            self.assertEqual([r["status"] for r in records], ["ok", "ok"])
            self.assertTrue(gates["volume_is_one"])
            self.assertTrue(gates["count_matches"])
            self.assertEqual(gates["metrics"]["maxRays"], 129)
            self.assertEqual(len(outputs), 2)
            self.assertEqual(records[0]["attempts"], 2)

            self.assertFalse(exact_gates(outputs, "weighted_leaves", 8)["count_matches"])
            self.assertEqual(exact_gates([first], "weighted_leaves", None)["volume_sum"], "1/3")
            third = write_shard(shard_dir, 2, "1/2", 1)
            self.assertFalse(
                exact_gates([first, third], "weighted_leaves", None)["volume_is_one"]
            )
            second.write_text("corrupted", encoding="utf-8")
            records, _ = audit_shards(shard_dir, 3)
            self.assertEqual(records[1]["status"], "corrupt")
            self.assertEqual(first.name, "shard-00000.out")

    def test_missing_and_incomplete_shards_are_retryable(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            shard_dir = Path(temp)
            write_shard(shard_dir, 0, "1/1", 1)
            incomplete = shard_dir / "shard-00001.out"
            incomplete.write_text(
                "weighted_leaves 1\nexact time 1s vol = 1/0\nc = 3/7\n", encoding="utf-8"
            )
            import hashlib

            (shard_dir / "shard-00001.sha256").write_text(
                hashlib.sha256(incomplete.read_bytes()).hexdigest(), encoding="utf-8"
            )
            records, _ = audit_shards(shard_dir, 3)
            self.assertEqual([r["status"] for r in records], ["ok", "incomplete", "missing"])
            with self.assertRaisesRegex(ValueError, "denominator"):
                exact_gates([incomplete], "weighted_leaves", None)
            trailing = shard_dir / "shard-00003.out"
            trailing.write_text(
                "weighted_leaves 1\nexact time 1s vol = 1/1 trailing\nc = 3/7\n",
                encoding="utf-8",
            )
            (shard_dir / "shard-00003.sha256").write_text(
                hashlib.sha256(trailing.read_bytes()).hexdigest(), encoding="utf-8"
            )
            records, _ = audit_shards(shard_dir, 4)
            self.assertEqual(records[3]["status"], "incomplete")
            with self.assertRaisesRegex(ValueError, "exactly one complete"):
                exact_gates([trailing], "weighted_leaves", None)

            records, _ = audit_shards(shard_dir, 4)
            self.assertEqual(records[1]["status"], "incomplete")
            with self.assertRaisesRegex(ValueError, "denominator"):
                exact_gates([incomplete], "weighted_leaves", None)

    def test_cli_writes_retry_list_and_fails_on_incomplete_run(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            shards = root / "shards"
            shards.mkdir()
            write_shard(shards, 0, "1/1", 1)
            result = subprocess.run(
                [
                    sys.executable,
                    "ops/verify_run.py",
                    "--s3-base",
                    "s3://example/prefix/run",
                    "--n-shards",
                    "2",
                    "--local-dir",
                    str(shards),
                    "--output-dir",
                    str(root / "report"),
                ],
                check=False,
                capture_output=True,
                text=True,
            )
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertEqual((root / "report/retry.txt").read_text(), "1\n")
            summary = json.loads((root / "report/summary.json").read_text())
            self.assertEqual(summary["status_counts"], {"ok": 1, "missing": 1})

    def test_audits_use_immutable_retry_keys_and_never_republish_stale_merge(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            shards = root / "shards"
            shards.mkdir()
            write_shard(shards, 0, "1/2", 3)
            second = write_shard(shards, 1, "1/2", 4)
            fake_bin = root / "bin"
            fake_bin.mkdir()
            fake_aws = fake_bin / "aws"
            fake_aws.write_text(
                "#!/usr/bin/env python3\n"
                "import os, shutil, sys\n"
                "from pathlib import Path\n"
                "source, destination = sys.argv[3], sys.argv[4]\n"
                "root = Path(os.environ['FAKE_AWS_ROOT'])\n"
                "target = root / destination.removeprefix('s3://')\n"
                "target.parent.mkdir(parents=True, exist_ok=True)\n"
                "shutil.copyfile(source, target)\n",
                encoding="utf-8",
            )
            fake_aws.chmod(0o755)
            env = {
                **os.environ,
                "PATH": f"{fake_bin}:{os.environ['PATH']}",
                "FAKE_AWS_ROOT": str(root / "fake-s3"),
            }
            command = [
                sys.executable,
                "ops/verify_run.py",
                "--s3-base",
                "s3://example/prefix/run",
                "--n-shards",
                "2",
                "--local-dir",
                str(shards),
                "--output-dir",
                str(root / "report"),
                "--upload-results",
            ]
            first = subprocess.run(command, env=env, check=False, capture_output=True, text=True)
            self.assertEqual(first.returncode, 0, first.stderr)
            second.unlink()
            (shards / "shard-00001.sha256").unlink()
            later = subprocess.run(command, env=env, check=False, capture_output=True, text=True)
            self.assertEqual(later.returncode, 1, later.stderr)

            s3_root = root / "fake-s3/example/prefix/run"
            retries = list((s3_root / "retries").glob("retry-*.txt"))
            self.assertEqual(len(retries), 2)
            self.assertNotEqual(retries[0].name, retries[1].name)
            merges = list((s3_root / "result/audits").glob("*/merge.txt"))
            summaries = list((s3_root / "result/audits").glob("*/summary.json"))
            self.assertEqual(len(merges), 1)
            self.assertEqual(len(summaries), 2)
            latest = max(summaries, key=lambda path: path.stat().st_mtime_ns)
            report = json.loads(latest.read_text(encoding="utf-8"))
            self.assertEqual(report["merge_gates"]["status"], "not_run")


if __name__ == "__main__":
    unittest.main()
