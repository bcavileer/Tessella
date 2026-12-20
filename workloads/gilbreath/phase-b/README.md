# Deep-row scan

`blocks.c` scans the triangle of halved prime gaps. Its input is the sequence
of odd-prime half-gaps below `X`; each later row is formed by adjacent absolute
differences. The scanner records per-row maxima, zero runs and `{0, d}` spans,
plus checkpoint statistics. [`blocks.c`](./blocks.c) is workload code.

## Shard and merge contract

`blocks --shard INDEX COUNT ...` assigns each shard a disjoint interval of
starting columns. It reads a warm-up and right-hand halo, so rows and runs
crossing an interval boundary are calculated without gaps or double-counting.
Each shard emits the usual scanner records plus its shard ID and total count.
The output validator checks each shard; `deep_rows.py merge-shards` combines
the additive window counts and takes the maxima across shards. Equal witnesses
are resolved by a stable row/value/column ordering, independent of thread and
shard scheduling.

The scanner is built into the image from this source, not downloaded or
compiled by the Batch worker. To build all Gilbreath C programs locally from
the repository root:

```bash
make -C workloads/gilbreath all
```

Run the focused Python and fake-S3 integration tests:

```bash
python3 -B -m unittest discover \
  -s workloads/gilbreath/tests -p 'test_*.py'
```

## Production run

The production run uses 24 independent shards, 4 vCPUs and 6,144 MiB per
shard. This requests 96 Spot vCPUs total. The Batch job definition retries
interrupted/infra-failed array children; only the affected shard restarts.
Follow the [AWS Batch runner guide](../../../ops/README.md) for stack setup,
image publication, auditing and teardown. Use these workload-specific values
when creating the run:

```bash
SHARD_CMD='bash /opt/workload/bin/deep-rows.sh run full {shard_id} 24'
SHARD_VALIDATE_CMD='python3 /opt/workload/bin/deep_rows.py validate-shard --stage full "$SHARD_OUT"'
N_SHARDS=24
MAX_VCPUS=96
JOB_VCPUS=4
JOB_MEMORY_MIB=6144
```

Create the manifest with that command template and shard count, then submit the
array with `JOB_VCPUS`, `JOB_MEMORY_MIB`, and `SHARD_VALIDATE_CMD` exported.
Audit all 24 checksum sidecars with exact-sum gates disabled and use the
workload merger as the custom gate:

```bash
python3 -B ops/verify_run.py --s3-base "$S3_BASE" \
  --manifest "$RUN_DIR/manifest.json" --output-dir "$RUN_DIR/audit" \
  --skip-exact-gates \
  --gate-cmd "python3 workloads/gilbreath/phase-b/deep_rows.py merge-shards \
    --stage full \
    --output \"$RUN_DIR/merged.txt\" {outs}" \
  --upload-results
```

The merge output contains the full 4,096-row summary. Preserve and archive that
merged output with the audit records (upload it to `$S3_BASE/result/merged.txt`
after the gate passes).
The scanner's workload is about `4.1 × 10^9` half-gaps times
4,096 rows, approximately `1.7 × 10^13` cell updates.
