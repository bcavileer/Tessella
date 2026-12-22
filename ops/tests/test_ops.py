from __future__ import annotations

import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

from ops import run
from ops.verify_run import AuditError, audit

ROOT = Path(__file__).resolve().parents[2]
GATE = "sh -c 'cat \"$@\" > {result_dir}/total' gate {outs}"


def manifest(count: int = 3, **extra: object) -> dict[str, object]:
    return {
        "run_id": "test",
        "build_sha": "new",
        "shard_count": count,
        "command": "work {shard_id}",
        "validator": 'grep -qx ok "$SHARD_OUT"',
        "gate": GATE,
        **extra,
    }


def write_shard(directory: Path, shard: int, text: str = "ok\n", build: str = "new",
                command: str | None = None, checksum: str | None = None) -> None:
    name = f"shard-{shard:05d}"
    (directory / f"{name}.out").write_text(text, encoding="utf-8")
    meta = {
        "sha256": checksum or hashlib.sha256(text.encode()).hexdigest(),
        "build_sha": build,
        "command": command or f"work {shard}",
    }
    (directory / f"{name}.meta.json").write_text(json.dumps(meta), encoding="utf-8")


class AuditTests(unittest.TestCase):
    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.shards = Path(temp.name) / "shards"
        self.report = Path(temp.name) / "report"
        self.shards.mkdir()
        self.report.mkdir()

    def test_valid_shards_run_the_gate(self) -> None:
        for shard in range(3):
            write_shard(self.shards, shard)
        summary = audit(manifest(), self.shards, self.report, "a1")
        self.assertEqual(summary["status"], "passed")
        self.assertEqual(summary["retry_shards"], [])
        self.assertEqual((self.report / "gate/total").read_text(), "ok\nok\nok\n")

    def test_each_defect_sends_the_shard_to_retry(self) -> None:
        write_shard(self.shards, 0, checksum="0" * 64)
        write_shard(self.shards, 1, build="old")
        write_shard(self.shards, 2, command="work 9")
        write_shard(self.shards, 3, text="bad\n")
        write_shard(self.shards, 5)
        summary = audit(manifest(6), self.shards, self.report, "a1")
        self.assertEqual(summary["retry_shards"], [0, 1, 2, 3, 4])
        reasons = [record["reasons"] for record in summary["shards"]]
        self.assertEqual(reasons[0], ["checksum mismatch"])
        self.assertEqual(reasons[1], ["build old != new"])
        self.assertEqual(reasons[2], ["command differs from manifest"])
        self.assertEqual(reasons[3], ["validator rejected output"])
        self.assertEqual(reasons[4], ["missing"])
        self.assertEqual(summary["gate"], {"status": "not_run"})
        self.assertFalse((self.report / "gate").exists())

    def test_repaired_shards_keep_their_source_provenance(self) -> None:
        write_shard(self.shards, 0, build="old")
        write_shard(self.shards, 1)
        copied = {"0": {"run": "earlier", "build_sha": "old", "command": "work 0", "sha256": "x"}}
        summary = audit(manifest(2, repair={"copied": copied}), self.shards, self.report, "a1")
        self.assertEqual(summary["status"], "passed")

    def test_failed_gate_is_kept_apart(self) -> None:
        for shard in range(3):
            write_shard(self.shards, shard)
        summary = audit(manifest(gate="false {outs}"), self.shards, self.report, "a1")
        self.assertEqual(summary["status"], "failed")
        self.assertEqual(summary["retry_shards"], [])
        self.assertTrue((self.report / "failed").is_dir())
        self.assertFalse((self.report / "gate").exists())

    def test_incomplete_manifest_is_not_judged(self) -> None:
        with self.assertRaises(AuditError):
            audit(manifest(gate=""), self.shards, self.report, "a1")


class ProfileTests(unittest.TestCase):
    def write_profile(self, **changes: object) -> Path:
        profile = json.loads((ROOT / "workloads/selftest/runs/rehearsal.json").read_text())
        profile.update(changes)
        temp = tempfile.NamedTemporaryFile("w", suffix=".json", delete=False)
        self.addCleanup(Path(temp.name).unlink)
        with temp:
            json.dump({k: v for k, v in profile.items() if v is not None}, temp)
        return Path(temp.name)

    def test_shard_count_is_expanded(self) -> None:
        profile = run.load_profile(self.write_profile())
        self.assertEqual(profile["command"], "selftest-shard {shard_id} 4 1000000 30")
        self.assertEqual(profile["gate"], "selftest-gate 4 1000000 {result_dir} {outs}")

    def test_invalid_profiles_are_refused(self) -> None:
        for changes in ({"preflight_command": "selftest-shard 0 1 10"},
                        {"gate": "selftest-gate {result_dir}"},
                        {"capacity_type": "spot"},
                        {"attempts": True},
                        {"interrupt_after_seconds": None},
                        {"extra": 1}):
            with self.subTest(changes=changes), self.assertRaises(run.OpsError):
                run.load_profile(self.write_profile(**changes))

    def test_run_names_cannot_escape_their_prefix(self) -> None:
        run.check_run_id("repair-2")
        for name in ("", "Events", "a/b", "a.b", "-a", "a" * 41):
            with self.subTest(name=name), self.assertRaises(run.OpsError):
                run.check_run_id(name)


class InstanceFitTests(unittest.TestCase):
    def test_each_instance_holds_exactly_one_job(self) -> None:
        problems = run.instance_fit(2, 3072, {
            "c5.large": (2, 4096),
            "c5.xlarge": (4, 8192),
            "small": (2, 3200),
        })
        self.assertEqual(problems, [
            "c5.xlarge (4 vCPU, 8192 MiB) fits 2 jobs",
            "small (2 vCPU, 3200 MiB) is too small",
        ])


class NetworkTests(unittest.TestCase):
    def lookup(self, replies: dict[str, dict[str, object]]) -> list[str]:
        with mock.patch.object(run, "aws_json", lambda *args: replies[args[1]]):
            return run.default_network()

    def test_workers_use_the_default_vpc(self) -> None:
        parameters = self.lookup({
            "describe-vpcs": {"Vpcs": [{"VpcId": "vpc-1"}]},
            "describe-subnets": {"Subnets": [{"SubnetId": "subnet-b"}, {"SubnetId": "subnet-a"}]},
            "describe-security-groups": {"SecurityGroups": [{"GroupId": "sg-1"}]},
        })
        self.assertEqual(parameters, ["SubnetIds=subnet-a,subnet-b", "SecurityGroupId=sg-1"])

    def test_region_without_a_default_vpc_is_refused(self) -> None:
        with self.assertRaises(run.OpsError):
            self.lookup({"describe-vpcs": {"Vpcs": []}})


class ManifestTests(unittest.TestCase):
    def test_redeploy_matches_apart_from_creation_time(self) -> None:
        first = {"run_id": "r", "build_sha": "a", "created_at": "t1"}
        self.assertTrue(run.same_manifest(first, {**first, "created_at": "t2"}))
        self.assertFalse(run.same_manifest(first, {**first, "build_sha": "b"}))


class StatusTests(unittest.TestCase):
    def test_latest_submission_owns_each_shard(self) -> None:
        submissions = [
            {"kind": "retry", "job_id": "R", "shards": [1], "submitted_at": "2"},
            {"kind": "preflight", "job_id": "P", "shards": [0], "submitted_at": "0"},
            {"kind": "shards", "job_id": "S", "shards": [0, 1], "submitted_at": "1"},
        ]
        jobs = {
            "S:0": {"status": "SUCCEEDED", "attempts": [{}, {}], "startedAt": 0, "stoppedAt": 9000},
            "S:1": {"status": "FAILED", "attempts": [{"statusReason": "Host EC2 terminated"}]},
            "R": {"status": "RUNNING", "attempts": [{"statusReason": "Host EC2 terminated"}],
                  "startedAt": 1000, "container": {"logStreamName": "stream"}},
        }
        rows = run.status_rows(submissions, jobs, now=11.0)
        self.assertEqual([(row["shard"], row["state"], row["attempts"], row["elapsed_seconds"])
                          for row in rows],
                         [("shard-00000", "SUCCEEDED", 2, 9), ("shard-00001", "RUNNING", 2, 10)])
        self.assertEqual(rows[1]["log_stream"], "stream")


if __name__ == "__main__":
    unittest.main()
