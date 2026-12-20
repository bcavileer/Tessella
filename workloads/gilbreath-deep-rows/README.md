# Deep-row scan workload

This workload runs the unchanged `blocks.c` scanner described in
[`deep-rows-runbook.md`](../../docs/research/gilbreath/scripts/phase-b/deep-rows-runbook.md)
as one multicore AWS Batch job per stage. It does not split the scan into an
array: `blocks.c` already parallelizes internally and cannot checkpoint.

The adapter downloads `blocks.c` from `<S3_BASE>/inputs/blocks.c`, verifies the
runbook-pinned SHA-256, compiles it on the Batch host, then runs the exact pilot
or full-run arguments. The runner stores scanner stdout in `.out` and stderr
in `.log`. `deep_rows.py` validates output shape and compares results using
the runbook's tie-normalization rules.

## Build contract

The shared image workflow installs `gcc`, `libc6-dev`, and `libgomp1` so the
unchanged scanner can be compiled at job runtime. The image build itself does
not compile or modify `blocks.c`.

Run focused tests from the repository root:

```bash
python3 -B -m unittest discover \
  -s workloads/gilbreath-deep-rows/tests -p 'test_*.py'
```

The tests exercise the reference comparisons, a deliberately mismatched
reference, and a tiny scan through `ops/worker.sh` against fake S3.

## Running a stage

The stage submit helper accepts `pilot` or `full`. It submits one non-array job,
overrides the Batch container request to four vCPUs and 6 GiB, and sets one
attempt so an interrupted multi-hour scan is not automatically restarted. The
scan peaks around 3 GB, and 6 GiB leaves room for the ECS agent on the Batch
stack's default 4-vCPU, 8 GiB instance types.

The pilot's time limit is two hours. The full scan's limit comes from the
pilot: set `PILOT_WALL_SECONDS` to the pilot's measured wall time, and the
limit is that time × 43 (the runbook's full-to-pilot work ratio) × 2.

Before submitting, define `JOB_QUEUE`, `JOB_DEFINITION`, and `S3_BASE` for the
run stack, and upload the unchanged source file:

```bash
aws s3 cp docs/research/gilbreath/scripts/phase-b/blocks.c \
  "$S3_BASE/inputs/blocks.c" --only-show-errors
```

Generate a one-job manifest, then submit either stage:

```bash
RUN_ID=${S3_BASE##*/}
BUILD_SHA='REPLACE-WITH-IMAGE-BUILD-SHA'
IMAGE_URI='REPLACE-WITH-IMMUTABLE-ECR-DIGEST-URI'
RUN_DIR="$HOME/tessella-runs/$RUN_ID"
mkdir -p "$RUN_DIR"
SHARD_CMD='bash /opt/workload/bin/deep-rows.sh run pilot {shard_id}'
python3 -B ops/make_manifest.py --run-id "$RUN_ID" --n-shards 1 \
  --build-sha "$BUILD_SHA" --image "$IMAGE_URI" \
  --command-template "$SHARD_CMD" --output "$RUN_DIR/manifest.json"
aws s3 cp "$RUN_DIR/manifest.json" "$S3_BASE/manifest.json" --only-show-errors

export JOB_QUEUE JOB_DEFINITION S3_BASE
bash workloads/gilbreath-deep-rows/submit-stage.sh pilot
```

For the full stage, generate a fresh run ID and manifest, and change `pilot` to
`full` in `SHARD_CMD` and the submit command. Take the pilot's wall time from
the `# wall=` line of its shard log (or `wall_seconds` in its audit summary)
and pass it as `PILOT_WALL_SECONDS=<seconds>`. The source checksum is checked by
the worker before compilation. Container logs and a SHA-256 checksum accompany
the output.

Audit from the repository root, using the matching reference. For the pilot:

```bash
python3 -B ops/verify_run.py --s3-base "$S3_BASE" \
  --manifest "$RUN_DIR/manifest.json" --output-dir "$RUN_DIR/audit" \
  --skip-exact-gates \
  --gate-cmd "python3 workloads/gilbreath-deep-rows/deep_rows.py compare \
    --stage pilot --reference docs/research/gilbreath/scripts/phase-b/data/blocks-4e9-r2048.txt {outs}" \
  --upload-results
```

For the full stage use `--stage full` and
`data/blocks-1e11.txt`. The full comparison checks every checkpoint and rows
0–511, ignoring only tie-dependent column positions. A passing audit writes
the output, log, checksum and audit records under the run's S3 prefix.

Do not automatically retry a Spot-interrupted scan: it starts over from the
beginning. Archive the output, log, checksum, comparison, and machine metadata
before deleting the per-run compute stack.
