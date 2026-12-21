# Plan: deep rows to 10¹² on AWS Batch

Scan rows 0–4,095 of the triangle of odd-prime half-gaps below 10¹², with the `e12` stage of
[`deep-rows.sh`](deep-rows.sh) and [`deep_rows.py`](deep_rows.py). It is the 10¹¹ production run
of the [deep-row guide](README.md) with ten times the width. Run it after c₈ has finished; both
draw on the same 96 vCPUs. The published image must include the `e12` stage.

## Values

```bash
RUN_ID="e12-$(date -u +%Y%m%d-%H%M%S)"
RUN_STACK="tessella-$RUN_ID"
BUCKET_NAME="tessella-$ACCOUNT_ID-$AWS_REGION-$RUN_ID"
RUN_DIR="tmp/tessella-runs/$RUN_ID"
SHARD_CMD='bash /opt/workload/bin/deep-rows.sh run e12 {shard_id} 96'
SHARD_VALIDATE_CMD='python3 /opt/workload/bin/deep_rows.py validate-shard --stage e12 "$SHARD_OUT"'
N_SHARDS=96
MAX_VCPUS=96
JOB_VCPUS=4
JOB_MEMORY_MIB=6144
ATTEMPT_TIMEOUT=0
GATE_CMD='python3 /opt/workload/bin/deep_rows.py merge-shards --stage e12 --output {result_dir}/merged.txt {outs}'
SKIP_EXACT_GATES=true

deploy_run
bash ops/aws/submit.sh full "$N_SHARDS"
```

96 shards instead of the 24 used at 10¹¹ keep each shard near an hour, so a Spot interruption
costs little; 24 run at a time. `blocks` streams the half-gaps in superblocks of about 10⁹, so
memory per shard does not grow with X and 6,144 MiB is enough, as at 10¹¹.

## Expected cost and time

37,607,912,016 half-gaps times 4,096 rows is about 1.5 × 10¹⁴ cell updates, nine times the
10¹¹ run. At the rate measured locally (about 10⁸ cell updates per second per thread) that is
about 430 vCPU-hours: roughly 4.5 hours at 96 vCPUs, and a Spot cost of roughly USD 15–25.

## Done when

The finalize job `SUCCEEDED` with 96 `ok` shards and the merge gate passing: the merged output
has the `e12` header, 37,607,912,016 half-gaps, 4,096 `ROW` lines and all twelve checkpoints.
`fetch_results` then downloads `merged.txt`.

## Sanity check

Every checkpoint and window-count line up to 10¹¹ must equal the 10¹¹ production run, and rows
0–511 at 10¹² must equal the local 512-row run of 19 Dec (longest zero run 43 at row 511,
longest {0, d} stretch 36). Only the row or d named for tied stretches may differ. The
random-bits model predicts a mean longest zero run near 34.5 for rows 2,048–4,095 and a
maximum around 44–46.
