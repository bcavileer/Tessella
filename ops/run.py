#!/usr/bin/env python3
"""Deploy, submit, retry, audit, inspect and fetch shard runs.

A run is defined by a profile, workloads/<workload>/runs/<profile>.json. Every
command takes the run's name and reads everything else from the profile, the
run's manifest or its stack; nothing is read from the environment except the
AWS CLI's own settings.

  run.py deploy <profile.json> <run> [--repair-of <run> --rerun 3,7]
  run.py submit <run> [--shards 3,97] [--attempt-timeout SECONDS]
  run.py retry <run> [--audit <audit-id>] [--attempt-timeout SECONDS] [--attempts N]
  run.py finalize <run>
  run.py status <run> [--why] [--timing]
  run.py fetch <run> <directory>
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
STACK_PREFIX = "tessella-run-"
RUN_ID = re.compile(r"[a-z0-9][a-z0-9-]{0,39}")
# Memory the ECS agent and OS keep back; Batch cannot give it to a job.
USABLE_MEMORY_FRACTION = 0.92

PROFILE_FIELDS: dict[str, type | tuple[type, ...]] = {
    "workload": str,
    "shard_count": int,
    "command": str,
    "validator": str,
    "gate": str,
    "preflight_command": str,
    "vcpus": int,
    "memory_mib": int,
    "max_vcpus": int,
    "capacity_type": str,
    "attempts": int,
    "attempt_timeout_seconds": int,
    "instance_types": list,
    "interrupt_after_seconds": int,
    "checkpoint_seconds": int,
}


class OpsError(Exception):
    """A refusal or failure to report to the operator."""


# Profiles, manifests and checks that need no AWS calls.


def check_attempt_timeout(settings: dict[str, Any], seconds: int) -> None:
    if seconds < 60:
        raise OpsError("attempt timeout must be at least 60 seconds")
    for key in ("interrupt_after_seconds", "checkpoint_seconds"):
        if settings.get(key, 0) > seconds // 2:
            raise OpsError(f"{key} must be at most half of the attempt timeout")


def load_profile(path: Path, attempt_timeout: int | None = None) -> dict[str, Any]:
    try:
        profile = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        raise OpsError(f"cannot read profile {path}: {error}") from error
    if not isinstance(profile, dict):
        raise OpsError("profile must be a JSON object")
    profile.setdefault("checkpoint_seconds", 0)
    if attempt_timeout is not None:
        profile["attempt_timeout_seconds"] = attempt_timeout
    missing = sorted(set(PROFILE_FIELDS) - set(profile))
    unknown = sorted(set(profile) - set(PROFILE_FIELDS))
    if missing or unknown:
        raise OpsError(f"profile fields: missing {missing}, unknown {unknown}")
    for key, kind in PROFILE_FIELDS.items():
        if not isinstance(profile[key], kind) or isinstance(profile[key], bool):
            raise OpsError(f"profile field {key} must be {kind.__name__}")
    for key in ("command", "validator", "gate", "preflight_command"):
        if not profile[key].strip():
            raise OpsError(f"profile field {key} must not be empty")
    for key in ("command", "preflight_command"):
        if "{shard_id}" not in profile[key]:
            raise OpsError(f"{key} must contain {{shard_id}}")
    if "{outs}" not in profile["gate"].split():
        raise OpsError("gate must contain {outs} as a separate word")
    checks = {
        "shard_count": 1 <= profile["shard_count"] <= 10000,
        "vcpus": profile["vcpus"] >= 1,
        "memory_mib": profile["memory_mib"] >= 512,
        "max_vcpus": profile["max_vcpus"] >= profile["vcpus"],
        "capacity_type": profile["capacity_type"] in {"SPOT", "EC2"},
        "attempts": 1 <= profile["attempts"] <= 10,
        "checkpoint_seconds": profile["checkpoint_seconds"] >= 0,
        "instance_types": bool(profile["instance_types"])
        and all(isinstance(t, str) and t for t in profile["instance_types"]),
        "interrupt_after_seconds": profile["interrupt_after_seconds"] >= 0,
    }
    bad = [key for key, ok in checks.items() if not ok]
    if bad:
        raise OpsError(f"profile fields out of range: {', '.join(bad)}")
    check_attempt_timeout(profile, profile["attempt_timeout_seconds"])
    count = str(profile["shard_count"])
    for key in ("command", "gate", "preflight_command"):
        profile[key] = profile[key].replace("{shard_count}", count)
    return profile


def check_run_id(run: str) -> None:
    if not RUN_ID.fullmatch(run):
        raise OpsError("run name must be 1-40 lowercase letters, digits or hyphens")


def instance_fit(vcpus: int, memory_mib: int, types: dict[str, tuple[int, int]]) -> list[str]:
    """Problems with each instance type: it must hold exactly one job."""
    problems = []
    for name, (type_vcpus, type_mib) in sorted(types.items()):
        usable = int(type_mib * USABLE_MEMORY_FRACTION)
        jobs = min(type_vcpus // vcpus, usable // memory_mib)
        if jobs < 1:
            problems.append(f"{name} ({type_vcpus} vCPU, {type_mib} MiB) is too small")
        elif jobs > 1:
            problems.append(f"{name} ({type_vcpus} vCPU, {type_mib} MiB) fits {jobs} jobs")
    return problems


def build_manifest(
    profile: dict[str, Any],
    profile_path: str,
    run: str,
    build_sha: str,
    image: str,
) -> dict[str, Any]:
    manifest = {
        "schema_version": 2,
        "run_id": run,
        "profile": profile_path,
        "build_sha": build_sha,
        "image": image,
        **profile,
        "created_at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
    }
    return manifest


def same_manifest(left: dict[str, Any], right: dict[str, Any]) -> bool:
    def strip(manifest: dict[str, Any]) -> dict[str, Any]:
        return {key: value for key, value in manifest.items() if key != "created_at"}

    return strip(left) == strip(right)


def stack_parameters(manifest: dict[str, Any]) -> list[str]:
    values = {
        "RunId": manifest["run_id"],
        "ImageUri": manifest["image"],
        "ShardCommand": manifest["command"],
        "ShardValidateCommand": manifest["validator"],
        "PreflightCommand": manifest["preflight_command"],
        "ShardCount": manifest["shard_count"],
        "JobVcpus": manifest["vcpus"],
        "JobMemoryMib": manifest["memory_mib"],
        "MaxVcpus": manifest["max_vcpus"],
        "CapacityType": manifest["capacity_type"],
        "Attempts": manifest["attempts"],
        "AttemptTimeoutSeconds": manifest["attempt_timeout_seconds"],
        "InstanceTypes": ",".join(manifest["instance_types"]),
        "InterruptAfterSeconds": manifest["interrupt_after_seconds"],
        "CheckpointSeconds": manifest["checkpoint_seconds"],
    }
    return [f"{key}={value}" for key, value in values.items()]


def parse_shard_list(text: str) -> list[int]:
    shards = [line.strip() for line in text.splitlines() if line.strip()]
    if not all(line.isdecimal() for line in shards):
        raise OpsError("shard list contains something other than shard numbers")
    return [int(line) for line in shards]


def checkpoint_key(run: str, shard: int, build_sha: str, command: str) -> str:
    """Object key bound to one run, shard, image build and resolved command."""
    identity = hashlib.sha256(
        build_sha.encode("utf-8") + b"\0" + command.encode("utf-8")
    ).hexdigest()[:16]
    return f"checkpoints/{run}/shard-{shard:05d}.{identity}.ckpt"


def checkpoint_object_state(bucket: str, key: str) -> dict[str, Any]:
    """Return live checkpoint size, preserving lookup failures as unknown."""
    try:
        result = subprocess.run(
            ["aws", "s3api", "head-object", "--bucket", bucket, "--key", key,
             "--query", "ContentLength", "--output", "text"],
            capture_output=True, text=True, check=False,
        )
    except OSError as error:
        return {"state": "unknown", "reason": str(error)}
    if result.returncode == 0:
        try:
            return {"state": "present", "bytes": int(result.stdout.strip())}
        except ValueError:
            return {"state": "unknown", "reason": "S3 returned an invalid content length"}
    error = result.stderr.strip()
    if any(token in error.lower() for token in ("404", "not found", "nosuchkey")):
        return {"state": "missing"}
    return {"state": "unknown", "reason": error or "S3 lookup failed"}


def checkpoint_states(bucket: str, run: str, keys: list[str]) -> dict[str, dict[str, Any]]:
    """Read one run-scoped S3 listing for the requested current checkpoint states."""
    try:
        reply = aws_json(
            "s3api", "list-objects-v2", "--bucket", bucket,
            "--prefix", f"checkpoints/{run}/",
        )
    except OpsError as error:
        return {key: {"state": "unknown", "reason": str(error)} for key in keys}
    found = {
        item["Key"]: item.get("Size")
        for item in reply.get("Contents", [])
        if isinstance(item.get("Key"), str)
    }
    states = {}
    for key in keys:
        if key not in found:
            states[key] = {"state": "missing"}
        elif not isinstance(found[key], int) or found[key] < 0:
            states[key] = {"state": "unknown", "reason": "S3 returned an invalid object size"}
        else:
            states[key] = {"state": "present", "bytes": found[key]}
    return states


def checkpoint_decision(
    bucket: str,
    run: str,
    shard: int,
    manifest: dict[str, Any],
    job: dict[str, Any] | None,
    object_state: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Whether the current checkpoint is safe to resume from on manual retry."""
    command = manifest["command"].replace("{shard_id}", str(shard))
    key = checkpoint_key(run, shard, manifest["build_sha"], command)
    state = object_state if object_state is not None else checkpoint_object_state(bucket, key)
    result = {"shard": shard, "key": key, **state, "blocked": False}
    if state["state"] == "unknown":
        result.update(blocked=True, reason=f"cannot verify checkpoint state: {state['reason']}")
    elif state["state"] == "present" and state["bytes"] > 0:
        attempts = (job or {}).get("attempts", [])
        reason = (
            (attempts[-1].get("statusReason", "") if attempts else "")
            or (job or {}).get("statusReason", "")
        )
        # Both outcomes stop the container from outside, so the last uploaded checkpoint stands.
        if "Host EC2" in reason:
            result["reason"] = "last Batch attempt lost its host; checkpoint can resume"
        elif any("exceeded timeout" in text for text in (
                reason, (job or {}).get("statusReason", ""))):
            result["reason"] = "last Batch attempt timed out; checkpoint can resume"
        elif attempts:
            result.update(
                blocked=True,
                reason=f"checkpoint has {state['bytes']} bytes but last Batch outcome "
                f"was not a host loss or timeout ({reason or 'no reason'})",
            )
        else:
            result.update(
                blocked=True,
                reason=f"checkpoint has {state['bytes']} bytes but the last Batch outcome "
                "is unknown; clearing this key loses saved progress",
            )
    return result


SHARD_SUBMISSIONS = {"shards", "retry"}


def latest_shard_jobs(submissions: list[dict[str, Any]]) -> dict[int, str]:
    """Map each shard to the job ID from its newest shard/retry submission."""
    latest: dict[int, tuple[str, str]] = {}
    for submission in sorted(submissions, key=lambda item: item["submitted_at"]):
        if submission["kind"] not in SHARD_SUBMISSIONS:
            continue
        shards = submission["shards"]
        for index, shard in enumerate(shards):
            job_id = submission["job_id"] if len(shards) == 1 else f"{submission['job_id']}:{index}"
            latest[shard] = submission["submitted_at"], job_id
    return {shard: job_id for shard, (_, job_id) in latest.items()}


def status_rows(
    submissions: list[dict[str, Any]], jobs: dict[str, dict[str, Any]], now: float
) -> list[dict[str, Any]]:
    """One row per shard from its most recent submission."""
    latest: dict[int, dict[str, Any]] = {}
    for submission in sorted(submissions, key=lambda item: item["submitted_at"]):
        if submission["kind"] not in SHARD_SUBMISSIONS:
            continue
        shards = submission["shards"]
        for index, shard in enumerate(shards):
            job_id = submission["job_id"] if len(shards) == 1 else f"{submission['job_id']}:{index}"
            latest[shard] = {"job_id": job_id, "submission": submission["kind"]}
    rows = []
    for shard, source in sorted(latest.items()):
        job = jobs.get(source["job_id"], {})
        attempts = job.get("attempts", [])
        reason = (attempts[-1].get("statusReason") if attempts else None) or job.get("statusReason", "")
        started = job.get("startedAt")
        stopped = job.get("stoppedAt")
        elapsed = None
        if started is not None:
            elapsed = int(((stopped or now * 1000) - started) / 1000)
        rows.append({
            "shard": f"shard-{shard:05d}",
            "state": job.get("status", "UNKNOWN"),
            "attempts": len(attempts) + (1 if job.get("status") in {"RUNNING", "STARTING"} else 0),
            "reason": reason,
            "elapsed_seconds": elapsed,
            "log_stream": job.get("container", {}).get("logStreamName", ""),
            "job_id": source["job_id"],
            "submission": source["submission"],
        })
    return rows


# AWS and Git calls.


def run_command(*args: str, capture: bool = True) -> str:
    try:
        result = subprocess.run(list(args), capture_output=capture, text=True, check=False)
    except OSError as error:
        raise OpsError(f"cannot run {args[0]}: {error}") from error
    if result.returncode != 0:
        message = (result.stderr or "").strip() if capture else ""
        raise OpsError(f"{' '.join(args[:3])} failed: {message}")
    return result.stdout if capture else ""


def aws_json(*args: str) -> Any:
    text = run_command("aws", *args, "--output", "json")
    return json.loads(text) if text.strip() else {}



def export_value(name: str) -> str:
    exports = aws_json("cloudformation", "list-exports")
    for export in exports.get("Exports", []):
        if export["Name"] == name:
            return export["Value"]
    raise OpsError(f"export {name} not found; is the foundation stack deployed in this region?")


def s3_exists(bucket: str, key: str) -> bool:
    result = subprocess.run(
        ["aws", "s3api", "head-object", "--bucket", bucket, "--key", key],
        capture_output=True, text=True, check=False,
    )
    if result.returncode == 0:
        return True
    if "404" in result.stderr or "Not Found" in result.stderr:
        return False
    raise OpsError(f"cannot check s3://{bucket}/{key}: {result.stderr.strip()}")


def s3_read(uri: str) -> str:
    return run_command("aws", "s3", "cp", uri, "-", "--only-show-errors")


def s3_write(uri: str, text: str) -> None:
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".json") as stream:
        stream.write(text)
        stream.flush()
        run_command("aws", "s3", "cp", stream.name, uri, "--only-show-errors")


def stack_name(run: str) -> str:
    return STACK_PREFIX + run


def stack_outputs(run: str) -> dict[str, str]:
    stacks = aws_json("cloudformation", "describe-stacks", "--stack-name", stack_name(run))
    outputs = stacks["Stacks"][0].get("Outputs", [])
    return {output["OutputKey"]: output["OutputValue"] for output in outputs}


def run_base(bucket: str, run: str) -> str:
    return f"s3://{bucket}/runs/{run}"


def read_manifest(bucket: str, run: str) -> dict[str, Any]:
    return json.loads(s3_read(f"{run_base(bucket, run)}/manifest.json"))


def clean_commit() -> str:
    if run_command("git", "-C", str(ROOT), "status", "--porcelain").strip():
        raise OpsError("the working tree has uncommitted changes; commit and build first")
    return run_command("git", "-C", str(ROOT), "rev-parse", "HEAD").strip()


def image_for(workload: str, build_sha: str) -> str:
    tag = f"{workload}-{build_sha}"
    name = export_value("TessellaImageRepositoryName")
    repository = aws_json("ecr", "describe-repositories", "--repository-names", name)
    uri = repository["repositories"][0]["repositoryUri"]
    try:
        images = aws_json("ecr", "describe-images", "--repository-name", name,
                          "--image-ids", f"imageTag={tag}")
    except OpsError as error:
        raise OpsError(f"no image tagged {tag}; build this commit first") from error
    return f"{uri}@{images['imageDetails'][0]['imageDigest']}"


def describe_instance_types(names: list[str]) -> dict[str, tuple[int, int]]:
    reply = aws_json("ec2", "describe-instance-types", "--instance-types", *names)
    found = {
        item["InstanceType"]: (item["VCpuInfo"]["DefaultVCpus"], item["MemoryInfo"]["SizeInMiB"])
        for item in reply.get("InstanceTypes", [])
    }
    unknown = sorted(set(names) - set(found))
    if unknown:
        raise OpsError(f"unknown instance types: {', '.join(unknown)}")
    return found


def default_network() -> list[str]:
    """Stack parameters that place the workers in the region's default VPC."""
    vpcs = aws_json("ec2", "describe-vpcs", "--filters", "Name=is-default,Values=true").get("Vpcs", [])
    if not vpcs:
        raise OpsError("this region has no default VPC; an administrator can create one "
                       "with `aws ec2 create-default-vpc`")
    in_vpc = f"Name=vpc-id,Values={vpcs[0]['VpcId']}"
    subnets = aws_json("ec2", "describe-subnets", "--filters", in_vpc,
                       "Name=default-for-az,Values=true").get("Subnets", [])
    groups = aws_json("ec2", "describe-security-groups", "--filters", in_vpc,
                      "Name=group-name,Values=default").get("SecurityGroups", [])
    if not subnets or not groups:
        raise OpsError(f"default VPC {vpcs[0]['VpcId']} has no default subnets")
    subnet_ids = ",".join(sorted(subnet["SubnetId"] for subnet in subnets))
    return [f"SubnetIds={subnet_ids}", f"SecurityGroupId={groups[0]['GroupId']}"]


def copy_for_repair(
    bucket: str, source_run: str, run: str, shard_count: int, rerun: list[int]
) -> dict[str, Any]:
    source = read_manifest(bucket, source_run)
    if source["shard_count"] != shard_count:
        raise OpsError(f"{source_run} has {source['shard_count']} shards, the profile {shard_count}")
    skipped = set(rerun)
    remaining = [shard for shard in range(shard_count) if shard not in skipped]
    if not remaining:
        return {"of": source_run, "rerun": rerun, "copied": {}}
    try:
        import boto3
        from boto3.s3.transfer import TransferConfig
        from botocore.exceptions import BotoCoreError, ClientError
    except ImportError as error:
        raise OpsError("repair copies require boto3; install ops/requirements-repair.txt") from error
    try:
        s3 = boto3.client("s3", region_name=os.environ.get("AWS_REGION"))
    except (BotoCoreError, ClientError) as error:
        raise OpsError(f"cannot initialize S3 repair client: {error}") from error
    transfer = TransferConfig(use_threads=False)

    def copy_shard(shard: int) -> tuple[str, dict[str, Any]]:
        name = f"shard-{shard:05d}"
        src = f"runs/{source_run}/shards/{name}"
        dest = f"runs/{run}/shards/{name}"
        try:
            for suffix in (".out", ".meta.json", ".log"):
                s3.copy({"Bucket": bucket, "Key": src + suffix}, bucket, dest + suffix,
                        Config=transfer)
            with closing(s3.get_object(Bucket=bucket, Key=dest + ".meta.json")["Body"]) as body:
                meta = json.load(body)
            digest = hashlib.sha256()
            with closing(s3.get_object(Bucket=bucket, Key=dest + ".out")["Body"]) as body:
                for chunk in body.iter_chunks(chunk_size=1024 * 1024):
                    digest.update(chunk)
            provenance = {"run": source_run, "build_sha": meta["build_sha"],
                          "command": meta["command"], "sha256": meta["sha256"]}
        except (BotoCoreError, ClientError, KeyError, TypeError, ValueError) as error:
            raise OpsError(f"{source_run}/{name}: cannot copy or verify output: {error}") from error
        if digest.hexdigest() != provenance["sha256"]:
            raise OpsError(f"{source_run}/{name}: copied output does not match its checksum")
        return str(shard), provenance

    with closing(s3), ThreadPoolExecutor(max_workers=8) as pool:
        copied = dict(pool.map(copy_shard, remaining))
    return {"of": source_run, "rerun": rerun, "copied": copied}


def submit_job(name: str, queue: str, definition: str, size: int,
               shard_list: str | None = None, depends_on: str | None = None, *,
               attempt_timeout: int | None = None,
               retry_strategy: dict[str, Any] | None = None) -> str:
    request: dict[str, Any] = {"jobName": name, "jobQueue": queue, "jobDefinition": definition}
    if size > 1:
        request["arrayProperties"] = {"size": size}
    if shard_list:
        request["containerOverrides"] = {
            "environment": [{"name": "SHARD_LIST", "value": shard_list}]
        }
    if depends_on:
        request["dependsOn"] = [{"jobId": depends_on}]
    if attempt_timeout is not None:
        request["timeout"] = {"attemptDurationSeconds": attempt_timeout}
    if retry_strategy is not None:
        request["retryStrategy"] = retry_strategy
    reply = aws_json("batch", "submit-job", "--cli-input-json", json.dumps(request))
    return reply["jobId"]


def record_submission(bucket: str, run: str, record: dict[str, Any]) -> None:
    stamp = record["submitted_at"].replace(":", "").replace("-", "")
    key = f"{run_base(bucket, run)}/submissions/{stamp}-{record['kind']}.json"
    s3_write(key, json.dumps(record, indent=2) + "\n")
    print(f"{record['kind']}: job {record['job_id']} ({len(record['shards'])} shards)")


def now_iso() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="milliseconds")


# Commands.


def deploy(args: argparse.Namespace) -> None:
    check_run_id(args.run)
    profile_path = Path(args.profile).resolve()
    profile = load_profile(profile_path, args.attempt_timeout)
    if (args.repair_of is None) != (args.rerun is None):
        raise OpsError("--repair-of and --rerun go together")
    bucket = export_value("TessellaSharedBucketName")
    if args.repair_of:
        check_run_id(args.repair_of)
        source = read_manifest(bucket, args.repair_of)
        if source["workload"] != profile["workload"]:
            raise OpsError(f"{args.repair_of} ran {source['workload']}, the profile {profile['workload']}")
    build_sha = clean_commit()
    image = image_for(profile["workload"], build_sha)
    problems = instance_fit(profile["vcpus"], profile["memory_mib"],
                            describe_instance_types(profile["instance_types"]))
    if problems:
        raise OpsError("instance types must hold exactly one job: " + "; ".join(problems))
    network = default_network()

    rerun: list[int] = []
    if args.repair_of:
        rerun = sorted(set(parse_shard_list(args.rerun.replace(",", "\n"))))
        if not rerun or rerun[-1] >= profile["shard_count"]:
            raise OpsError("--rerun must name shards of this run")

    relative = str(profile_path.relative_to(ROOT)) if profile_path.is_relative_to(ROOT) else str(profile_path)
    manifest = build_manifest(profile, relative, args.run, build_sha, image)
    if s3_exists(bucket, f"runs/{args.run}/manifest.json"):
        # Nothing is written to an existing run; its repair copies were made when it was created.
        existing = read_manifest(bucket, args.run)
        repair = existing.get("repair")
        wanted = {"of": args.repair_of, "rerun": rerun} if args.repair_of else None
        found = {"of": repair["of"], "rerun": repair["rerun"]} if repair else None
        if found != wanted or not same_manifest({**existing, "repair": None},
                                                {**manifest, "repair": None}):
            raise OpsError(f"run {args.run} already exists with a different definition")
        manifest = existing
    else:
        if args.repair_of:
            manifest["repair"] = copy_for_repair(
                bucket, args.repair_of, args.run, profile["shard_count"], rerun)
        s3_write(f"{run_base(bucket, args.run)}/manifest.json", json.dumps(manifest, indent=2) + "\n")

    run_command(
        "aws", "cloudformation", "deploy", "--stack-name", stack_name(args.run),
        "--template-file", str(ROOT / "ops/aws/batch-stack.yaml"),
        "--capabilities", "CAPABILITY_IAM", "--no-fail-on-empty-changeset",
        "--role-arn", export_value("TessellaCfnDeployRoleArn"),
        "--parameter-overrides", *stack_parameters(manifest), *network,
        capture=False,
    )
    print(f"deployed {stack_name(args.run)} with {image}")


def shard_targets(manifest: dict[str, Any]) -> list[int]:
    repair = manifest.get("repair")
    return repair["rerun"] if repair else list(range(manifest["shard_count"]))


def write_shard_list(bucket: str, run: str, name: str, shards: list[int]) -> str:
    uri = f"{run_base(bucket, run)}/retries/{name}.txt"
    s3_write(uri, "".join(f"{shard}\n" for shard in shards))
    return uri


def log_seconds(log: str) -> int | None:
    """Longest verified attempt the worker recorded in a shard log."""
    totals = [int(line[8:]) for line in log.splitlines()
              if line.startswith("# total=") and line[8:].isdecimal()]
    return max(totals, default=None)


def finished_timings(bucket: str, run: str) -> dict[int, int]:
    reply = aws_json("s3api", "list-objects-v2", "--bucket", bucket,
                     "--prefix", f"runs/{run}/shards/")
    names = {item["Key"].rsplit("/", 1)[1] for item in reply.get("Contents", [])}
    timings = {}
    for name in sorted(names):
        stem = name.removesuffix(".out")
        if name.endswith(".out") and f"{stem}.log" in names and stem.startswith("shard-"):
            seconds = log_seconds(s3_read(f"s3://{bucket}/runs/{run}/shards/{stem}.log"))
            if seconds is not None:
                timings[int(stem[6:])] = seconds
    return timings


def checkpoint_guard(bucket: str, run: str, manifest: dict[str, Any],
                     submissions: list[dict[str, Any]], shards: list[int]) -> None:
    """Refuse to resume a nonempty checkpoint unless the last attempt lost its host."""
    if manifest.get("checkpoint_seconds", 0) <= 0:
        return
    shard_jobs = latest_shard_jobs(submissions)
    job_ids = sorted({shard_jobs[shard] for shard in shards if shard in shard_jobs})
    jobs = describe_jobs(job_ids)
    keys = [
        checkpoint_key(
            run, shard, manifest["build_sha"],
            manifest["command"].replace("{shard_id}", str(shard)),
        )
        for shard in shards
    ]
    states = checkpoint_states(bucket, run, keys)
    blocks = [
        checkpoint_decision(
            bucket, run, shard, manifest,
            jobs.get(shard_jobs.get(shard, "")),
            states[checkpoint_key(
                run, shard, manifest["build_sha"],
                manifest["command"].replace("{shard_id}", str(shard)),
            )],
        )
        for shard in shards
    ]
    blocked = [item for item in blocks if item["blocked"]]
    if blocked:
        details = "; ".join(
            f"shard-{item['shard']:05d}: {item['reason']} "
            f"(s3://{bucket}/{item['key']})"
            for item in blocked
        )
        raise OpsError(f"submission blocked by unsafe checkpoints: {details}")


def submit_preflight(bucket: str, run: str, outputs: dict[str, str],
                     attempt_timeout: int | None) -> str:
    job = submit_job(f"{run}-preflight", outputs["JobQueue"], outputs["PreflightJobDefinition"], 1,
                     attempt_timeout=attempt_timeout)
    record_submission(bucket, run, {
        "kind": "preflight", "job_id": job, "shards": [0], "submitted_at": now_iso(),
    })
    return job


def latest_preflight(submissions: list[dict[str, Any]]) -> str | None:
    latest = max((item for item in submissions if item["kind"] == "preflight"),
                 key=lambda item: item["submitted_at"], default=None)
    return latest["job_id"] if latest else None


def preflight_gate(bucket: str, run: str, outputs: dict[str, str],
                   submissions: list[dict[str, Any]], attempt_timeout: int | None) -> str | None:
    """The preflight job new shards must wait for, or None once the latest one passed."""
    previous = latest_preflight(submissions)
    state = describe_jobs([previous]).get(previous, {}).get("status") if previous else None
    if state == "SUCCEEDED":
        return None
    if state in {None, "FAILED"}:
        return submit_preflight(bucket, run, outputs, attempt_timeout)
    return previous


def submit(args: argparse.Namespace) -> None:
    check_run_id(args.run)
    bucket = export_value("TessellaSharedBucketName")
    manifest = read_manifest(bucket, args.run)
    timeout = manifest["attempt_timeout_seconds"] if args.attempt_timeout is None else args.attempt_timeout
    check_attempt_timeout(manifest, timeout)
    targets = shard_targets(manifest)
    submissions = load_submissions(bucket, args.run)
    if args.shards:
        shards = sorted(set(parse_shard_list(args.shards.replace(",", "\n"))))
        if not shards or not set(shards) <= set(targets):
            raise OpsError(f"--shards must name target shards of {args.run}")
    else:
        shards = sorted(set(targets) - set(latest_shard_jobs(submissions)))
        if not shards:
            print("every target shard has been submitted; use status, finalize or retry")
            return
    checkpoint_guard(bucket, args.run, manifest, submissions, shards)
    shard_list = write_shard_list(bucket, args.run, f"submit-{time.time_ns()}", shards)
    outputs = stack_outputs(args.run)
    preflight = preflight_gate(bucket, args.run, outputs, submissions, args.attempt_timeout)
    job = submit_job(f"{args.run}-shards", outputs["JobQueue"], outputs["JobDefinition"], len(shards),
                     shard_list, depends_on=preflight, attempt_timeout=args.attempt_timeout)
    record_submission(bucket, args.run, {
        "kind": "shards", "job_id": job, "shards": shards, "shard_list": shard_list,
        "depends_on": preflight, "submitted_at": now_iso(),
        "attempt_timeout_seconds": timeout,
    })


def latest_audit(bucket: str, run: str) -> str:
    reply = aws_json("s3api", "list-objects-v2", "--bucket", bucket,
                     "--prefix", f"runs/{run}/result/audits/", "--delimiter", "/")
    audits = sorted(item["Prefix"].rstrip("/").rsplit("/", 1)[1]
                    for item in reply.get("CommonPrefixes", []))
    if not audits:
        raise OpsError(f"run {run} has no audits; run `run.py finalize {run}` first")
    return audits[-1]


def retry(args: argparse.Namespace) -> None:
    check_run_id(args.run)
    bucket = export_value("TessellaSharedBucketName")
    manifest = read_manifest(bucket, args.run)
    if args.attempt_timeout is not None:
        check_attempt_timeout(manifest, args.attempt_timeout)
    if args.attempts is not None and not 1 <= args.attempts <= 10:
        raise OpsError("--attempts must be between 1 and 10")
    timeout = manifest["attempt_timeout_seconds"] if args.attempt_timeout is None else args.attempt_timeout
    audit_id = args.audit or latest_audit(bucket, args.run)
    summary = json.loads(s3_read(f"{run_base(bucket, args.run)}/result/audits/{audit_id}/summary.json"))
    shard_list = summary["retry_list"]
    shards = parse_shard_list(s3_read(shard_list))
    if not shards:
        print(f"audit {audit_id} has nothing to retry")
        return
    submissions = load_submissions(bucket, args.run)
    checkpoint_guard(bucket, args.run, manifest, submissions, shards)
    outputs = stack_outputs(args.run)
    definition = outputs["JobDefinition"]
    retry_strategy = None
    if args.attempts is not None:
        reply = aws_json("batch", "describe-job-definitions", "--job-definitions", definition)
        definitions = reply.get("jobDefinitions", [])
        if len(definitions) != 1 or definitions[0]["jobDefinitionArn"] != definition:
            raise OpsError(f"could not verify retry policy for {definition}")
        retry_strategy = {**definitions[0].get("retryStrategy", {}), "attempts": args.attempts}
    preflight = preflight_gate(bucket, args.run, outputs, submissions, args.attempt_timeout)
    job = submit_job(f"{args.run}-retry", outputs["JobQueue"], definition, len(shards),
                     shard_list, depends_on=preflight, attempt_timeout=args.attempt_timeout,
                     retry_strategy=retry_strategy)
    record_submission(bucket, args.run, {
        "kind": "retry", "job_id": job, "shards": shards, "shard_list": shard_list,
        "audit_id": audit_id, "depends_on": preflight,
        "submitted_at": now_iso(), "attempt_timeout_seconds": timeout,
        "attempts": args.attempts if args.attempts is not None else manifest["attempts"],
    })


def finalize(args: argparse.Namespace) -> None:
    check_run_id(args.run)
    bucket = export_value("TessellaSharedBucketName")
    outputs = stack_outputs(args.run)
    job = submit_job(f"{args.run}-finalize", outputs["JobQueue"], outputs["FinalizeJobDefinition"], 1)
    record_submission(bucket, args.run, {
        "kind": "finalize", "job_id": job, "shards": [], "submitted_at": now_iso(),
    })


def load_submissions(bucket: str, run: str) -> list[dict[str, Any]]:
    reply = aws_json("s3api", "list-objects-v2", "--bucket", bucket,
                     "--prefix", f"runs/{run}/submissions/")
    return [json.loads(s3_read(f"s3://{bucket}/{item['Key']}"))
            for item in reply.get("Contents", [])]


def describe_jobs(job_ids: list[str]) -> dict[str, dict[str, Any]]:
    jobs = {}
    for start in range(0, len(job_ids), 100):
        reply = aws_json("batch", "describe-jobs", "--jobs", *job_ids[start:start + 100])
        jobs.update({job["jobId"]: job for job in reply.get("jobs", [])})
    return jobs


def host_loss_causes(run: str, jobs: list[dict[str, Any]]) -> dict[str, str]:
    """Map each lost-host attempt's container instance to what the event log recorded."""
    arns = sorted({attempt["container"]["containerInstanceArn"]
                   for job in jobs for attempt in job.get("attempts", [])
                   if "Host EC2" in attempt.get("statusReason", "")
                   and attempt.get("container", {}).get("containerInstanceArn")})
    if not arns:
        return {}
    environments = aws_json("batch", "describe-compute-environments", "--compute-environments",
                            stack_outputs(run)["ComputeEnvironment"])
    cluster = environments["computeEnvironments"][0]["ecsClusterArn"]
    log_group = export_value("TessellaEventsLogGroupName")
    causes = {}
    for start in range(0, len(arns), 100):
        reply = aws_json("ecs", "describe-container-instances", "--cluster", cluster,
                         "--container-instances", *arns[start:start + 100])
        for instance in reply.get("containerInstances", []):
            ec2_id = instance["ec2InstanceId"]
            events = aws_json("logs", "filter-log-events", "--log-group-name", log_group,
                              "--filter-pattern", f'"{ec2_id}" "Spot Instance Interruption Warning"',
                              "--max-items", "1")
            spot = bool(events.get("events"))
            causes[instance["containerInstanceArn"]] = (
                f"{ec2_id}: Spot reclaim" if spot else f"{ec2_id}: lost, no Spot warning recorded")
    return causes


def status(args: argparse.Namespace) -> None:
    check_run_id(args.run)
    bucket = export_value("TessellaSharedBucketName")
    submissions = load_submissions(bucket, args.run)
    if not submissions:
        raise OpsError(f"run {args.run} has no submissions")
    ids = []
    for submission in submissions:
        size = len(submission["shards"])
        ids.append(submission["job_id"])
        if submission["kind"] in SHARD_SUBMISSIONS and size > 1:
            ids.extend(f"{submission['job_id']}:{index}" for index in range(size))
    jobs = describe_jobs(ids)
    for submission in sorted(submissions, key=lambda item: item["submitted_at"]):
        if submission["kind"] in {"preflight", "finalize"}:
            job = jobs.get(submission["job_id"], {})
            print(f"{submission['kind']:<10} {job.get('status', 'UNKNOWN'):<10} "
                  f"{job.get('statusReason', '')}")
    causes = host_loss_causes(args.run, list(jobs.values())) if args.why else {}
    for row in status_rows(submissions, jobs, time.time()):
        elapsed = "-" if row["elapsed_seconds"] is None else f"{row['elapsed_seconds']}s"
        print(f"{row['shard']} {row['state']:<10} attempts={row['attempts']} "
              f"elapsed={elapsed} {row['reason']} {row['log_stream']}".rstrip())
        if args.why:
            for attempt in jobs.get(row["job_id"], {}).get("attempts", []):
                arn = attempt.get("container", {}).get("containerInstanceArn")
                if arn in causes:
                    print(f"    {causes[arn]}")
    manifest = read_manifest(bucket, args.run)
    if args.timing:
        timed = finished_timings(bucket, args.run)
        latest = max((item for item in submissions if item["kind"] in SHARD_SUBMISSIONS),
                     key=lambda item: item["submitted_at"], default={})
        timeout = latest.get("attempt_timeout_seconds", manifest["attempt_timeout_seconds"])
        if timed:
            slowest = max(timed, key=lambda shard: timed[shard])
            print(f"{len(timed)} shards timed; slowest shard-{slowest:05d} took "
                  f"{timed[slowest]}s (latest timeout {timeout}s)")
        else:
            print(f"no shard timings yet (latest timeout {timeout}s)")
    if args.why:
        if manifest.get("checkpoint_seconds", 0) > 0:
            shard_jobs = latest_shard_jobs(submissions)
            shard_ids = sorted(shard_jobs)
            keys = [
                checkpoint_key(
                    args.run, shard, manifest["build_sha"],
                    manifest["command"].replace("{shard_id}", str(shard)),
                )
                for shard in shard_ids
            ]
            states = checkpoint_states(bucket, args.run, keys)
            for shard, key in zip(shard_ids, keys):
                job_id = shard_jobs[shard]
                decision = checkpoint_decision(
                    bucket, args.run, shard, manifest, jobs.get(job_id), states[key],
                )
                if decision["state"] == "missing" or (
                    decision["state"] == "present" and decision["bytes"] == 0
                ):
                    continue
                state = (
                    f"{decision['bytes']} bytes"
                    if decision["state"] == "present"
                    else "state unknown"
                )
                reason = decision.get("reason", "")
                print(f"    checkpoint shard-{shard:05d}: {state}; {reason} "
                      f"(s3://{bucket}/{decision['key']})".rstrip())


def fetch(args: argparse.Namespace) -> None:
    check_run_id(args.run)
    bucket = export_value("TessellaSharedBucketName")
    run_command("aws", "s3", "sync", f"{run_base(bucket, args.run)}/", args.directory,
                "--only-show-errors", capture=False)
    print(f"fetched {args.run} into {args.directory}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    command = commands.add_parser("deploy", help="write the manifest and deploy the run stack")
    command.add_argument("profile")
    command.add_argument("run")
    command.add_argument("--repair-of", help="copy valid shards from this run")
    command.add_argument("--rerun", help="comma-separated shards to recompute")
    command.add_argument("--attempt-timeout", type=int, metavar="SECONDS",
                         help="per-attempt timeout; default the profile's attempt_timeout_seconds")
    command.set_defaults(handler=deploy)
    command = commands.add_parser("submit", help="submit shards not yet submitted, after the preflight")
    command.add_argument("run")
    command.add_argument("--shards", metavar="SHARDS",
                         help="comma-separated target shards to submit, such as timing samples")
    command.add_argument("--attempt-timeout", type=int, metavar="SECONDS",
                         help="per-attempt timeout; default the deployed timeout")
    command.set_defaults(handler=submit)
    command = commands.add_parser("retry", help="resubmit the shards an audit rejected")
    command.add_argument("run")
    command.add_argument("--audit", help="audit id; default the newest")
    command.add_argument("--attempt-timeout", type=int, metavar="SECONDS",
                         help="per-attempt timeout; default the deployed timeout")
    command.add_argument("--attempts", type=int, metavar="N",
                         help="total attempts per shard, including the first; default the deployed count")
    command.set_defaults(handler=retry)
    command = commands.add_parser("finalize", help="submit the audit and gate job")
    command.add_argument("run")
    command.set_defaults(handler=finalize)
    command = commands.add_parser("status", help="one line per shard")
    command.add_argument("run")
    command.add_argument("--why", action="store_true", help="explain lost hosts")
    command.add_argument("--timing", action="store_true",
                         help="read finished shard logs and report the slowest")
    command.set_defaults(handler=status)
    command = commands.add_parser("fetch", help="download the run's objects")
    command.add_argument("run")
    command.add_argument("directory")
    command.set_defaults(handler=fetch)
    args = parser.parse_args(argv)
    try:
        args.handler(args)
    except OpsError as error:
        print(f"run.py: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
