# Plan: exact c₈ on AWS Batch

Compute c₈ exactly with `gilx`: 2,000 independent shards, merged by exact rational sums.
Follow section 4 of the [shard runner guide](../../../ops/README.md) ("Deploy and run the
full campaign") with the values below. Sections 1–3 (setup, image, smoke run) are already
done; reuse `IMAGE_URI`, the VPC and the subnets. Make sure the published image was built
from a commit that has the 512-bit ray masks in `gil.c` (any commit since 19 Dec 2026).

## Values

```bash
RUN_ID="c8-$(date -u +%Y%m%d-%H%M%S)"
RUN_STACK="tessella-$RUN_ID"
BUCKET_NAME="tessella-$ACCOUNT_ID-$AWS_REGION-$RUN_ID"
RUN_DIR="tmp/tessella-runs/$RUN_ID"
SHARD_CMD='SYM=1 ./gilx 8 20 {shard_id} 2000'
N_SHARDS=2000
EXPECTED_COUNT=68719476736     # 2^36 sign cones, mirror pairs counted twice
MAX_VCPUS=96                   # the current Spot quota
ATTEMPT_TIMEOUT=0
ALERT_EMAIL=''
GATE_CMD=''
SKIP_EXACT_GATES=false

deploy_run
bash ops/aws/submit.sh full "$N_SHARDS"
```

Leave `JOB_VCPUS` and `JOB_MEMORY_MIB` unset: `gilx` is single-threaded and needs a few MB,
so the default of 1 vCPU and 1,024 MiB fits. Don't run the 10¹² deep-row scan at the same
time; both draw on the same 96 vCPUs.

## Expected cost and time

About 650–950 vCPU-hours in total, from sampled subtrees and the one shard finished on
19 Dec (1,746 CPU-seconds). At 96 vCPUs that is about 7–10 hours of wall time, longer if some
shards are much slower than average; only one shard has been timed. Spot cost is roughly
USD 25–45.

## Done when

The finalize job `SUCCEEDED` with 2,000 `ok` shards and both exact gates passing:
total volume exactly 1 and weighted count exactly 68,719,476,736. Then `fetch_results`
downloads `summary.json`, which holds c₈ as an exact fraction. Also note
`DET_FALLBACKS` (GMP fallbacks in the determinant code) and the slowest shards' times.

If a shard fails with exit 1 or 3 (`MAXR` or ray overflow), stop: that is a program limit,
not a Spot interruption, and retrying will not help.

## Sanity check

The exact gates are the real check. For a rough independent comparison, the floating-point
sampler gives c₈ to a few digits in minutes: `workloads/gilbreath/gil 8 r 22 <seed>`.
