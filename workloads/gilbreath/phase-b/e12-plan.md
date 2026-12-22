# Plan: deep rows to 10¹² on AWS Batch

Scan rows 0–4,095 of the triangle of odd-prime half-gaps below 10¹², with the `e12` stage of
[`deep-rows.sh`](deep-rows.sh) and [`deep_rows.py`](deep_rows.py). It is the 10¹¹ production run
of the [deep-row guide](README.md) with ten times the width. The image used for c₈ (built from
`fe60bdb`) predates the `e12` stage and the shard column ranges, so rebuild and publish the image
from a commit whose `blocks` prints `# shard=N shards=M columns=A..B` first, as in section 2 of
the [shard runner guide](../../../ops/README.md), and reuse the VPC and subnets. An older image
fails `validate-shard` on its first shard.

## Values

```bash
RUN_ID="e12-$(date -u +%Y%m%d-%H%M%S)"
RUN_STACK="tessella-$RUN_ID"
BUCKET_NAME="tessella-$ACCOUNT_ID-$AWS_REGION-$RUN_ID"
RUN_DIR="tmp/tessella-runs/$RUN_ID"
SHARD_CMD='bash /opt/workload/bin/deep-rows.sh run e12 {shard_id} 96'
N_SHARDS=96
MAX_VCPUS=96
ATTEMPT_TIMEOUT=0
ALERT_EMAIL=''
EXPECTED_COUNT=0     # unused with SKIP_EXACT_GATES=true; make_manifest needs an integer
GATE_CMD='python3 /opt/workload/bin/deep_rows.py merge-shards --stage e12 --output {result_dir}/merged.txt {outs}'
SKIP_EXACT_GATES=true
export SHARD_VALIDATE_CMD='python3 /opt/workload/bin/deep_rows.py validate-shard --stage e12 "$SHARD_OUT"'
export JOB_VCPUS=4 JOB_MEMORY_MIB=6144

deploy_run
bash ops/aws/submit.sh full "$N_SHARDS"
```

`submit.sh` runs as a child process, so it sees `SHARD_VALIDATE_CMD`, `JOB_VCPUS` and
`JOB_MEMORY_MIB` only if they are exported; unexported, the shards would run on 1 vCPU and
1,024 MiB without the shard check. `EXPECTED_COUNT` must be set because `deploy_run` always
passes it to `make_manifest.py`, which rejects an empty value; in a shell left over from the c₈
run it would otherwise still hold 2³⁶. After the run, `unset SHARD_VALIDATE_CMD JOB_VCPUS
JOB_MEMORY_MIB` so a later campaign in the same shell does not inherit them.

96 shards instead of the 24 used at 10¹¹ keep each shard near an hour, so a Spot interruption
costs little; 24 run at a time. `blocks` streams the half-gaps in superblocks of about 10⁹, so
memory per shard does not grow with X and 6,144 MiB is enough, as at 10¹¹. A shard counts the
primes below its start, below X and below each checkpoint with a prime-counting formula and
sieves only the ranges it reads, so counting takes about 16 seconds on 4 threads instead of
sieving all 5,000 ranges (about 3,500 thread-seconds per shard).

## Expected cost and time

37,607,912,016 half-gaps times 4,096 rows is about 1.5 × 10¹⁴ cell updates, nine times the
10¹¹ run. At the rate measured locally (about 10⁸ cell updates per second per thread) that is
about 430 vCPU-hours: roughly 4.5 hours at 96 vCPUs, and a Spot cost of roughly USD 15–25.
The c₈ run came out about 10–60% above its local estimate (1,056 vCPU-hours against
650–950), since a Batch vCPU is one hyperthread, so allow up to about 600 vCPU-hours, 6–7
hours and USD 35.

## Done when

The finalize job `SUCCEEDED` with 96 `ok` shards and the merge gate passing: the merged output
has the `e12` header, 37,607,912,016 half-gaps, 4,096 `ROW` lines and all twelve checkpoints.
`fetch_results` then downloads `merged.txt`.

## Sanity check

Nothing below is needed to launch; it is checked after `fetch_results`. Every checkpoint and
window-count line up to 10¹¹ must equal the 10¹¹ production run's `merged.txt` (not in the
repository: copy it next to the new result, or bring the new result to where it is). The window
counts must be computed for each checkpoint-truncated prefix, including when a `{0, d}` stretch
continues beyond that prefix. Rows 0–511 at 10¹² must equal the local 512-row run of 19 Dec
(longest zero run 43 at row 511, longest {0, d} stretch 36). Only the row or d named for tied
stretches may differ. The random-bits model predicts a mean longest zero run near 34.5 for rows
2,048–4,095 and a maximum around 44–46.
