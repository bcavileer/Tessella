from __future__ import annotations

import argparse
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
        self.assertEqual(profile["checkpoint_seconds"], 0)

    def test_checkpoint_intervals_must_be_at_most_half_the_timeout(self) -> None:
        accepted = run.load_profile(self.write_profile(
            attempt_timeout_seconds=60,
            interrupt_after_seconds=30,
            checkpoint_seconds=30,
        ))
        self.assertEqual(accepted["checkpoint_seconds"], 30)
        for changes in (
            {"attempt_timeout_seconds": 60, "interrupt_after_seconds": 31},
            {"attempt_timeout_seconds": 60, "checkpoint_seconds": 31},
            {"attempt_timeout_seconds": 60, "checkpoint_seconds": True},
        ):
            with self.subTest(changes=changes), self.assertRaises(run.OpsError):
                run.load_profile(self.write_profile(**changes))

    def test_invalid_profiles_are_refused(self) -> None:
        for changes in ({"preflight_command": "selftest-shard 0 1 10"},
                        {"gate": "selftest-gate {result_dir}"},
                        {"capacity_type": "spot"},
                        {"attempts": True},
                        {"interrupt_after_seconds": None},
                        {"extra": 1}):
            with self.subTest(changes=changes), self.assertRaises(run.OpsError):
                run.load_profile(self.write_profile(**changes))

    def test_checkpoint_profile_wires_stack_parameter(self) -> None:
        profile = run.load_profile(ROOT / "workloads/selftest/runs/checkpoint-rehearsal.json")
        manifest_data = run.build_manifest(profile, "profile.json", "test", "build", "image")
        self.assertIn("CheckpointSeconds=1", run.stack_parameters(manifest_data))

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

    def test_latest_submission_maps_array_indexes(self) -> None:
        submissions = [
            {"kind": "shards", "job_id": "S", "shards": [0, 1], "submitted_at": "1"},
            {"kind": "retry", "job_id": "R", "shards": [1], "submitted_at": "2"},
        ]
        self.assertEqual(run.latest_shard_jobs(submissions), {0: "S:0", 1: "R"})

    def test_checkpoint_retry_requires_safe_state(self) -> None:
        manifest_data = {"build_sha": "build", "command": "work {shard_id}"}
        original_key = run.checkpoint_key("run", 0, "build", "work 0")
        self.assertNotEqual(original_key, run.checkpoint_key("run", 0, "other", "work 0"))
        self.assertNotEqual(original_key, run.checkpoint_key("run", 0, "build", "work 1"))
        with mock.patch.object(run, "checkpoint_object_state",
                               return_value={"state": "missing"}):
            self.assertFalse(run.checkpoint_decision(
                "bucket", "run", 0, manifest_data, None)["blocked"])
        with mock.patch.object(run, "checkpoint_object_state",
                               return_value={"state": "present", "bytes": 0}):
            self.assertFalse(run.checkpoint_decision(
                "bucket", "run", 0, manifest_data, None)["blocked"])
        nonempty = {"state": "present", "bytes": 64}
        with mock.patch.object(run, "checkpoint_object_state", return_value=nonempty):
            self.assertFalse(run.checkpoint_decision(
                "bucket", "run", 0, manifest_data,
                {"attempts": [{"statusReason": "Host EC2 terminated"}]},
            )["blocked"])
            blocked = run.checkpoint_decision(
                "bucket", "run", 0, manifest_data,
                {"attempts": [{"statusReason": "Exit code 1"}]},
            )
            self.assertTrue(blocked["blocked"])
            self.assertIn("checkpoints/run/", blocked["key"])
            unknown = run.checkpoint_decision("bucket", "run", 0, manifest_data, None)
            self.assertTrue(unknown["blocked"])
            self.assertIn("loses saved progress", unknown["reason"])
        with mock.patch.object(run, "checkpoint_object_state",
                               return_value={"state": "unknown", "reason": "denied"}):
            blocked = run.checkpoint_decision(
                "bucket", "run", 0, manifest_data,
                {"attempts": [{"statusReason": "Host EC2 terminated"}]},
            )
            self.assertTrue(blocked["blocked"])
            self.assertIn("cannot verify", blocked["reason"])

    def test_checkpoint_listing_fails_closed(self) -> None:
        keys = ["checkpoints/run/shard-00000.a.ckpt", "checkpoints/run/shard-00001.b.ckpt"]
        with mock.patch.object(run, "aws_json", return_value={"Contents": [
            {"Key": keys[0], "Size": 17},
        ]}):
            self.assertEqual(run.checkpoint_states("bucket", "run", keys), {
                keys[0]: {"state": "present", "bytes": 17},
                keys[1]: {"state": "missing"},
            })
        with mock.patch.object(run, "aws_json", side_effect=run.OpsError("access denied")):
            states = run.checkpoint_states("bucket", "run", keys)
        self.assertTrue(all(state["state"] == "unknown" for state in states.values()))

    def test_retry_refuses_live_blocked_checkpoint_before_submission(self) -> None:
        summary = json.dumps({"retry_list": "s3://bucket/retries/list.txt"})
        submissions = [{"kind": "shards", "job_id": "S", "shards": [0, 1],
                        "submitted_at": "1"}]
        with (
            mock.patch.object(run, "export_value", return_value="bucket"),
            mock.patch.object(run, "read_manifest", return_value={
                "checkpoint_seconds": 1, "build_sha": "build", "command": "work {shard_id}",
            }),
            mock.patch.object(run, "s3_read", side_effect=[summary, "0\n1\n"]),
            mock.patch.object(run, "load_submissions", return_value=submissions),
            mock.patch.object(run, "latest_shard_jobs", return_value={0: "S:0", 1: "S:1"}),
            mock.patch.object(run, "describe_jobs", return_value={"S:0": {}, "S:1": {}}),
            mock.patch.object(run, "checkpoint_states", return_value={
                run.checkpoint_key("run", 0, "build", "work 0"): {"state": "missing"},
                run.checkpoint_key("run", 1, "build", "work 1"): {"state": "present", "bytes": 3},
            }),
            mock.patch.object(run, "checkpoint_decision", side_effect=[
                {"shard": 0, "key": "checkpoints/run/key0", "blocked": False},
                {"shard": 1, "key": "checkpoints/run/key1", "blocked": True,
                 "reason": "outcome unknown"},
            ]),
            mock.patch.object(run, "stack_outputs") as stack_outputs,
            mock.patch.object(run, "submit_job") as submit_job,
        ):
            with self.assertRaisesRegex(run.OpsError, "checkpoints/run/key1"):
                run.retry(argparse.Namespace(run="run", audit="old-audit"))
        stack_outputs.assert_not_called()
        submit_job.assert_not_called()


if __name__ == "__main__":
    unittest.main()
