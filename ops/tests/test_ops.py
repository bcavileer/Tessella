from __future__ import annotations

import argparse
import collections
import hashlib
import io
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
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

    def test_attempt_timeout_override_replaces_and_is_checked(self) -> None:
        path = self.write_profile(attempt_timeout_seconds=600)
        self.assertEqual(run.load_profile(path, 5400)["attempt_timeout_seconds"], 5400)
        for timeout in (59, 0):
            with self.subTest(timeout=timeout), self.assertRaises(run.OpsError):
                run.load_profile(path, timeout)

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
            self.assertFalse(run.checkpoint_decision(
                "bucket", "run", 0, manifest_data,
                {"statusReason": "Job attempt duration exceeded timeout",
                 "attempts": [{"container": {"exitCode": 143}}]},
            )["blocked"])
            self.assertFalse(run.checkpoint_decision(
                "bucket", "run", 0, manifest_data,
                {"statusReason": "Job attempt duration exceeded timeout",
                 "attempts": [{"statusReason": "Essential container in task exited"}]},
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
                "attempt_timeout_seconds": 3600,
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
                run.retry(argparse.Namespace(
                    run="run", audit="old-audit", attempt_timeout=None, attempts=None,
                ))
        stack_outputs.assert_not_called()
        submit_job.assert_not_called()


PASSED_PREFLIGHT = {"kind": "preflight", "job_id": "pre", "shards": [0], "submitted_at": "0"}


class RetryTests(unittest.TestCase):
    def test_submits_only_audit_shards_with_overrides_and_existing_exit_rules(self) -> None:
        definition = "arn:aws:batch:us-east-1:123456789012:job-definition/run:2"
        policy = [{"action": "RETRY", "onStatusReason": "Host EC2*"},
                  {"action": "EXIT", "onReason": "*"}]
        shard_list = "s3://bucket/runs/run/retries/list.txt"
        with (
            mock.patch.object(run, "export_value", return_value="bucket"),
            mock.patch.object(run, "read_manifest", return_value={
                "attempt_timeout_seconds": 3600, "attempts": 10,
            }),
            mock.patch.object(run, "s3_read", side_effect=[
                json.dumps({"retry_list": shard_list}), "3\n7\n",
            ]),
            mock.patch.object(run, "load_submissions", return_value=[PASSED_PREFLIGHT]),
            mock.patch.object(run, "describe_jobs", return_value={"pre": {"status": "SUCCEEDED"}}),
            mock.patch.object(run, "stack_outputs", return_value={
                "JobQueue": "queue", "JobDefinition": definition,
            }),
            mock.patch.object(run, "aws_json", side_effect=[
                {"jobDefinitions": [{"jobDefinitionArn": definition,
                                     "retryStrategy": {"attempts": 10, "evaluateOnExit": policy}}]},
                {"jobId": "retry-job"},
            ]) as aws,
            mock.patch.object(run, "record_submission") as record,
        ):
            run.retry(argparse.Namespace(run="run", audit="audit", attempt_timeout=7200, attempts=4))
        lookup, submit = aws.call_args_list
        self.assertEqual(lookup.args, ("batch", "describe-job-definitions", "--job-definitions", definition))
        self.assertEqual(json.loads(submit.args[-1]), {
            "jobName": "run-retry", "jobQueue": "queue", "jobDefinition": definition,
            "arrayProperties": {"size": 2},
            "containerOverrides": {"environment": [{"name": "SHARD_LIST", "value": shard_list}]},
            "timeout": {"attemptDurationSeconds": 7200},
            "retryStrategy": {"attempts": 4, "evaluateOnExit": policy},
        })
        submission = record.call_args.args[2]
        self.assertEqual(submission["shards"], [3, 7])
        self.assertEqual(submission["attempt_timeout_seconds"], 7200)
        self.assertEqual(submission["attempts"], 4)

    def test_audit_retry_reruns_a_failed_preflight_first(self) -> None:
        submissions = [PASSED_PREFLIGHT, {"kind": "shards", "job_id": "S", "shards": [0, 1],
                                          "submitted_at": "1"}]
        with (
            mock.patch.object(run, "export_value", return_value="bucket"),
            mock.patch.object(run, "read_manifest", return_value={
                "attempt_timeout_seconds": 3600, "attempts": 3,
            }),
            mock.patch.object(run, "s3_read", side_effect=[
                json.dumps({"retry_list": "s3://bucket/list.txt"}), "0\n1\n",
            ]),
            mock.patch.object(run, "load_submissions", return_value=submissions),
            mock.patch.object(run, "describe_jobs", return_value={"pre": {"status": "FAILED"}}),
            mock.patch.object(run, "stack_outputs", return_value={
                "JobQueue": "queue", "JobDefinition": "shard-def",
                "PreflightJobDefinition": "preflight-def",
            }),
            mock.patch.object(run, "submit_job", side_effect=["pre-2", "retry"]) as submit,
            mock.patch.object(run, "record_submission"),
        ):
            run.retry(argparse.Namespace(run="run", audit="audit", attempt_timeout=None,
                                         attempts=None))
        preflight, shards = submit.call_args_list
        self.assertEqual(preflight.args[2], "preflight-def")
        self.assertEqual(shards.kwargs["depends_on"], "pre-2")

    def test_refuses_unsafe_overrides_before_submission(self) -> None:
        for seconds, attempts, message in (
            (59, None, "at least 60"),
            (120, None, "checkpoint_seconds"),
            (None, 11, "between 1 and 10"),
        ):
            with (
                self.subTest(seconds=seconds, attempts=attempts),
                mock.patch.object(run, "export_value", return_value="bucket"),
                mock.patch.object(run, "read_manifest", return_value={"checkpoint_seconds": 61}),
                mock.patch.object(run, "submit_job") as submit,
                self.assertRaisesRegex(run.OpsError, message),
            ):
                run.retry(argparse.Namespace(
                    run="run", audit="audit", attempt_timeout=seconds, attempts=attempts,
                ))
            submit.assert_not_called()


class SubmitTests(unittest.TestCase):
    def setUp(self) -> None:
        self.settings = manifest(5, attempt_timeout_seconds=120, attempts=3)
        self.submissions: list[dict[str, object]] = [PASSED_PREFLIGHT]
        patches = {
            "export_value": mock.patch.object(run, "export_value", return_value="bucket"),
            "read_manifest": mock.patch.object(run, "read_manifest", return_value=self.settings),
            "load_submissions": mock.patch.object(run, "load_submissions",
                                                  return_value=self.submissions),
            "stack_outputs": mock.patch.object(run, "stack_outputs", return_value={
                "JobQueue": "queue", "JobDefinition": "shard-def",
                "PreflightJobDefinition": "preflight-def",
            }),
            "describe_jobs": mock.patch.object(run, "describe_jobs",
                                               return_value={"pre": {"status": "SUCCEEDED"}}),
            "s3_write": mock.patch.object(run, "s3_write"),
            "submit_job": mock.patch.object(run, "submit_job", return_value="job"),
            "record_submission": mock.patch.object(run, "record_submission",
                                                    side_effect=self.record),
        }
        self.mocks = {name: self.enterContext(patch) for name, patch in patches.items()}

    def record(self, bucket: str, run_id: str, submission: dict[str, object]) -> None:
        self.submissions.append(submission)

    def submit(self, timeout: int | None = None, shards: str | None = None) -> None:
        run.submit(argparse.Namespace(run="run", attempt_timeout=timeout, shards=shards))

    def test_samples_then_the_rest(self) -> None:
        self.submit(shards="4,0")
        self.assertEqual(self.submissions[-1]["shards"], [0, 4])
        self.assertIsNone(self.mocks["submit_job"].call_args.kwargs["depends_on"])
        self.submit(300)
        self.assertEqual(self.submissions[-1]["shards"], [1, 2, 3])
        self.assertEqual(self.mocks["submit_job"].call_args.kwargs["attempt_timeout"], 300)
        self.submit()
        self.assertEqual(self.mocks["submit_job"].call_count, 2)

    def test_explicit_resubmission_checks_checkpoints(self) -> None:
        self.settings.update(checkpoint_seconds=60)
        self.submissions.append({"kind": "shards", "job_id": "array", "shards": [0, 4],
                                 "submitted_at": "1"})
        with mock.patch.object(run, "checkpoint_states", return_value=collections.defaultdict(dict)), \
                mock.patch.object(run, "checkpoint_decision",
                                  return_value={"shard": 4, "key": "k", "blocked": True,
                                                "reason": "timed out"}):
            with self.assertRaisesRegex(run.OpsError, "shard-00004: timed out"):
                self.submit(shards="4")
        self.mocks["submit_job"].assert_not_called()

    def test_replacement_preflight_gets_the_override(self) -> None:
        self.mocks["describe_jobs"].return_value = {"pre": {"status": "FAILED"}}
        self.submit(300, shards="0")
        preflight, shards = self.mocks["submit_job"].call_args_list
        self.assertEqual(preflight.args[2], "preflight-def")
        self.assertEqual(preflight.kwargs["attempt_timeout"], 300)
        self.assertEqual(shards.kwargs["depends_on"], "job")

    def test_timing_reads_only_finished_shard_logs(self) -> None:
        listing = {"Contents": [{"Key": f"runs/run/shards/{name}"} for name in (
            "shard-00004.out", "shard-00004.log", "shard-00004.meta.json",
            "shard-00007.log", "shard-00009.out", "shard-00009.log",
        )]}
        logs = {"shard-00004.log": "# total=30\n# shard=4 attempt=2\n# total=61\n",
                "shard-00009.log": "# shard=9 attempt=1\n"}
        with mock.patch.object(run, "aws_json", return_value=listing), \
                mock.patch.object(run, "s3_read",
                                  side_effect=lambda uri: logs[uri.rsplit("/", 1)[1]]) as read:
            self.assertEqual(run.finished_timings("bucket", "run"), {4: 61})
        self.assertEqual(read.call_count, 2)


class RepairCopyTests(unittest.TestCase):
    def test_copies_only_kept_shards_and_checks_the_destination_output(self) -> None:
        class CopyError(Exception):
            pass

        payload = b"result"
        checksum = hashlib.sha256(payload).hexdigest()
        for failure in ("none", "copy", "checksum"):
            client = mock.Mock()
            client.copy.side_effect = CopyError("copy failed") if failure == "copy" else None

            def read_object(*, Bucket: str, Key: str) -> dict[str, object]:
                self.assertEqual(Bucket, "bucket")
                self.assertIn("runs/repair/shards/shard-00001.", Key)
                if Key.endswith(".meta.json"):
                    return {"Body": io.BytesIO(json.dumps({
                        "build_sha": "source-build", "command": "work 1", "sha256": checksum,
                    }).encode())}
                body = mock.Mock()
                body.iter_chunks.return_value = [payload[:2], b"bad" if failure == "checksum" else payload[2:]]
                return {"Body": body}

            client.get_object.side_effect = read_object
            sdk = mock.Mock(return_value=client)
            with (
                self.subTest(failure=failure),
                mock.patch.object(run, "read_manifest", return_value={"shard_count": 2}),
                mock.patch.dict("sys.modules", {
                    "boto3": SimpleNamespace(client=sdk),
                    "boto3.s3.transfer": SimpleNamespace(TransferConfig=mock.Mock()),
                    "botocore.exceptions": SimpleNamespace(BotoCoreError=CopyError, ClientError=CopyError),
                }),
            ):
                if failure == "none":
                    result = run.copy_for_repair("bucket", "source", "repair", 2, [0])
                    self.assertEqual(result["copied"], {"1": {
                        "run": "source", "build_sha": "source-build", "command": "work 1",
                        "sha256": checksum,
                    }})
                    self.assertEqual([call.args[:3] for call in client.copy.call_args_list], [
                        ({"Bucket": "bucket", "Key": f"runs/source/shards/shard-00001{suffix}"},
                         "bucket", f"runs/repair/shards/shard-00001{suffix}")
                        for suffix in (".out", ".meta.json", ".log")
                    ])
                else:
                    with self.assertRaisesRegex(run.OpsError, f"source/shard-00001: .*{failure}"):
                        run.copy_for_repair("bucket", "source", "repair", 2, [0])
                sdk.assert_called_once()
                client.close.assert_called_once()


if __name__ == "__main__":
    unittest.main()
