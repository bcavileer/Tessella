# AWS Batch shard runner

Run independent shards on AWS Batch, keep their outputs in S3, and validate
them before merging. See [AWS setup](SETUP.md) for administrator setup and image
publishing, and [checkpoints](CHECKPOINTS.md) for saving progress on Spot.

## Run a workload

1. **Deploy:** `ops/run.py deploy <profile.json> <run>`. Use a new run name
   (1–40 lowercase letters, digits or hyphens). Deploy pins the image from the
   published commit and writes the computation manifest once. Use
   `--attempt-timeout SECONDS` to override the profile on deployment.
2. **Sample:** `ops/run.py submit <run> --shards 3,97,120`. A short
   functional preflight runs first, then the listed shards. Pick shards from
   the likely slow end of the workload.
3. **Submit the rest:** once the samples finish, `status <run> --timing` shows
   the slowest time. Choose a timeout with headroom (about twice the slowest) and run
   `ops/run.py submit <run> --attempt-timeout SECONDS`, which submits every
   shard not yet submitted. Small test runs can skip step 2.
4. **Watch:** `ops/run.py status <run>`. Use `--why` for Spot events and
   checkpoint state. Batch logs are under `/tessella/runs/<run>`.
5. **Audit:** `ops/run.py finalize <run>` after the shards finish. The audit
   checks all outputs and runs the final gate only when every shard passes.
   The summary and gate results are under `result/audits/` in S3.
6. **Fetch:** `ops/run.py fetch <run> <directory>` after the audit passes.
7. **Tear down:** once jobs have finished, [delete the run stack](SETUP.md#delete-a-run-stack).
   S3 run data is retained.

### Timing and recovery

Each successful attempt records its running time in its shard log in S3
(`# total=`), written only after its output is verified, and `status --timing`
reports the slowest along with the latest submission's timeout. Time samples on
the actual AWS configuration, not CI or local rehearsals. A sample that resumed
from a checkpoint after a Spot interruption only measures its last attempt;
`status --why` shows its attempts. Nothing enforces a margin; a shard that times
out is retried with a longer limit and resumes from its checkpoint, if it has
one.

To resubmit particular shards, use `submit <run> --shards`. It accepts shards
that were submitted before, but do not resubmit a shard that is still running,
and do not run operator commands for the same run concurrently. A shard whose
output is already verified is skipped.

After an audit, `retry` resubmits the shards on its list (the latest audit, or
the one named by `--audit`). For example,
`ops/run.py retry <run> --attempt-timeout 7200 --attempts 4` changes the
per-attempt limit and the total attempt count for that submission only. Batch
does not automatically retry timeouts. If the latest preflight failed or can no
longer be found, `submit` and `retry` rerun it with the same timeout and hold
the shards until it passes. Nothing needs to be copied, rebuilt or redeployed
just to retry.

Create a separate repair run only when you need a separate result and want to
reuse some outputs. Install the [repair SDK dependency](requirements-repair.txt)
with `python3 -m pip install -r ops/requirements-repair.txt` in the operator's
Python environment. Then use `deploy <profile.json> <new-run> --repair-of
<source-run> --rerun 1,3`. The repair runs the current commit's image, like
any new run. It copies the other shards with their source provenance and
verifies their checksums.

## Workload profiles

Each workload supplies a `Makefile` (`clean`, `install` honoring `PREFIX`,
and `check` against the installed programs), `build-packages.txt`,
`runtime-packages.txt`, and a small `runs/rehearsal.json` for the one CI image
rehearsal. Local [rehearsal](rehearse.sh) is optional for troubleshooting. It
does not gate deploys or provide production timings.

| Field | Meaning |
| --- | --- |
| `workload` | Directory name under `workloads/` |
| `shard_count` | Total shards; `{shard_count}` expands to this value |
| `command` | Contains `{shard_id}`; data on stdout, progress on stderr |
| `validator` | Exits 0 when `$SHARD_OUT` is valid |
| `gate` | Runs over all outputs; `{outs}` is a separate word, `{result_dir}` is the destination |
| `preflight_command` | Short functional check; contains `{shard_id}` (shard 0) |
| `vcpus`, `memory_mib` | Resources per shard |
| `max_vcpus` | Compute environment's concurrency ceiling |
| `capacity_type` | `SPOT` or `EC2` |
| `instance_types` | Each instance must fit exactly one shard |
| `attempts` | Total Batch attempts per shard (1–10) |
| `attempt_timeout_seconds` | Per-attempt timeout, at least 60 seconds |
| `interrupt_after_seconds` | Test-only interruption hook; set to 0 for production |
| `checkpoint_seconds` | Optional (0 disables it); strongly recommended for expensive Spot shards with checkpoint support |

Positive checkpoint and interruption intervals must not exceed half the
attempt timeout.
