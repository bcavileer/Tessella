from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[3]
WORKLOAD = Path(__file__).resolve().parents[1]
SCRIPT = WORKLOAD / "deep_rows.py"
SOURCE = ROOT / "docs/research/gilbreath/scripts/phase-b/blocks.c"
DATA = ROOT / "docs/research/gilbreath/scripts/phase-b/data"


class DeepRowsTests(unittest.TestCase):
    def test_pilot_reference_is_tie_normalized(self) -> None:
        subprocess.run(
            [
                "python3", str(SCRIPT), "compare", "--stage", "pilot",
                "--reference", str(DATA / "blocks-4e9-r2048.txt"),
                str(DATA / "blocks-4e9-r2048.txt"),
            ],
            check=True,
            capture_output=True,
            text=True,
        )

    def test_full_reference_is_valid_and_compares_512_rows(self) -> None:
        reference = DATA / "blocks-1e11.txt"
        reference_text = reference.read_text(encoding="utf-8")
        tail = "".join(
            "ROW " + str(row) + " 0 0 0 0" + " 0 1 0" * 11 + "\n"
            for row in range(512, 4096)
        )
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "full.txt"
            output.write_text(
                reference_text.replace(
                    "# X=100000000000 R=512 ",
                    "# X=100000000000 R=4096 ",
                    1,
                ) + tail,
                encoding="utf-8",
            )
            subprocess.run(
                [
                    "python3", str(SCRIPT), "compare", "--stage", "full",
                    "--reference", str(reference), str(output),
                ],
                check=True,
                capture_output=True,
                text=True,
            )

    def test_mismatch_fails_the_reference_gate(self) -> None:
        reference = DATA / "blocks-4e9-r2048.txt"
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "changed.txt"
            text = reference.read_text(encoding="utf-8")
            output.write_text(text.replace("CP 1000000000 ", "CP 1000000001 ", 1), encoding="utf-8")
            result = subprocess.run(
                [
                    "python3", str(SCRIPT), "compare", "--stage", "pilot",
                    "--reference", str(reference), str(output),
                ],
                capture_output=True,
                text=True,
            )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("reference mismatch", result.stderr)

    def submit(self, stage: str, extra_env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as temp:
            fake_aws = Path(temp) / "aws"
            fake_aws.write_text(
                """#!/usr/bin/env python3
import json
import sys

args = sys.argv[1:]
request = args[args.index("--cli-input-json") + 1].removeprefix("file://")
print(json.dumps(json.load(open(request, encoding="utf-8"))))
""",
                encoding="utf-8",
            )
            fake_aws.chmod(0o755)
            env = os.environ | {
                "PATH": f"{temp}:{os.environ['PATH']}",
                "JOB_QUEUE": "queue",
                "JOB_DEFINITION": "definition",
                "S3_BASE": "s3://bucket/prefix/run",
            }
            env.pop("PILOT_WALL_SECONDS", None)
            return subprocess.run(
                ["bash", str(WORKLOAD / "submit-stage.sh"), stage],
                env=env | (extra_env or {}),
                capture_output=True,
                text=True,
            )

    def test_submit_stage_requests_one_multicore_attempt(self) -> None:
        result = self.submit("pilot")
        self.assertEqual(result.returncode, 0, result.stderr)
        request = json.loads(result.stdout)
        self.assertNotIn("arrayProperties", request)
        self.assertEqual(request["retryStrategy"], {"attempts": 1})
        self.assertEqual(request["containerOverrides"]["vcpus"], 4)
        self.assertEqual(request["containerOverrides"]["memory"], 6144)
        env = {
            entry["name"]: entry["value"]
            for entry in request["containerOverrides"]["environment"]
        }
        self.assertEqual(env["OMP_NUM_THREADS"], "4")
        self.assertEqual(env["SHARD_CMD"], "bash /opt/workload/bin/deep-rows.sh run pilot {shard_id}")

    def test_full_timeout_comes_from_the_pilot_wall_time(self) -> None:
        refused = self.submit("full")
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("PILOT_WALL_SECONDS", refused.stderr)

        result = self.submit("full", {"PILOT_WALL_SECONDS": "1000"})
        self.assertEqual(result.returncode, 0, result.stderr)
        request = json.loads(result.stdout)
        self.assertEqual(request["timeout"], {"attemptDurationSeconds": 86000})

    def test_tiny_scan_through_worker_and_fake_s3(self) -> None:
        if not shutil.which("gcc"):
            self.skipTest("gcc is required for the worker integration test")
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            s3_root = root / "s3"
            source_in_s3 = s3_root / "bucket/prefix/run/inputs/blocks.c"
            source_in_s3.parent.mkdir(parents=True)
            shutil.copyfile(SOURCE, source_in_s3)

            fake_aws = root / "bin/aws"
            fake_aws.parent.mkdir()
            fake_aws.write_text(
                """#!/usr/bin/env python3
import os
from pathlib import Path
import shutil
import sys

args = sys.argv[1:]
root = Path(os.environ["FAKE_S3_ROOT"])

def path(uri):
    return root / uri.removeprefix("s3://")

if args[:2] == ["s3api", "list-objects-v2"]:
    key = args[args.index("--prefix") + 1]
    print(key if (root / args[args.index("--bucket") + 1] / key).exists() else "None")
elif args[:2] == ["s3", "cp"]:
    source, destination = args[2], args[3]
    src = path(source) if source.startswith("s3://") else Path(source)
    dst = path(destination) if destination.startswith("s3://") else Path(destination)
    if destination == "-":
        sys.stdout.write(src.read_text())
    else:
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
else:
    raise SystemExit("unsupported fake aws command: " + repr(args))
""",
                encoding="utf-8",
            )
            fake_aws.chmod(0o755)
            worker = ROOT / "ops/worker.sh"
            command = f"bash {WORKLOAD / 'deep-rows.sh'} run tiny {{shard_id}}"
            validator = (
                f"python3 {SCRIPT} validate-output --stage tiny "
                '"$SHARD_OUT"'
            )
            env = os.environ | {
                "PATH": f"{fake_aws.parent}:{os.environ['PATH']}",
                "FAKE_S3_ROOT": str(s3_root),
                "S3_BASE": "s3://bucket/prefix/run",
                "SHARD_ID": "0",
                "SHARD_CMD": command,
                "SHARD_VALIDATE_CMD": validator,
                "OMP_NUM_THREADS": "1",
                "BUILD_SHA": "test",
            }
            subprocess.run(
                ["bash", str(worker)],
                cwd=WORKLOAD,
                env=env,
                check=True,
                capture_output=True,
                text=True,
                timeout=60,
            )
            remote = s3_root / "bucket/prefix/run/shards/shard-00000"
            self.assertTrue(Path(f"{remote}.out").is_file())
            self.assertTrue(Path(f"{remote}.sha256").is_file())
            self.assertTrue(Path(f"{remote}.log").is_file())


if __name__ == "__main__":
    unittest.main()
