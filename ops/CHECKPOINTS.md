# Workload checkpoints

Checkpoints are optional and strongly recommended for expensive Spot shards.
With `checkpoint_seconds` omitted or zero, the worker does no checkpoint I/O.
When enabled, it exposes `SHARD_CHECKPOINT_FILE` and uploads stable copies
when the file changes. Keys are scoped by run, shard, build and command under
`checkpoints/<run>/`, separate from shard outputs and normal fetches. Current
objects expire after 14 days and replaced versions after one day.

Treat a missing or empty file as a fresh start. Validate that restored state
is intact and belongs to the exact shard and computation. Report bad state to
stderr and ignore it. To save, write a temporary file in the same directory,
flush it, and rename it atomically over the checkpoint. Resuming must produce
the same output bytes as an uninterrupted attempt.

On command or validation failure, the worker replaces the checkpoint with an
empty object. It retries the write three times; if it cannot clear the
checkpoint, it keeps rejected output where possible and exits 4. Batch does not
retry that failure, or exit 1 (command/validator failure) or exit 3
(configuration error). Batch retries exit 2 (infrastructure failure) and
host loss up to the configured attempt count.

Once a shard's output is uploaded and verified, the worker clears its
checkpoint the same way, since a finished shard has nothing to resume. If that
clear fails, it only warns: the output already stands.

`ops/run.py status <run> --why` reports nonempty or unverified checkpoints
and their exact S3 keys. `submit` and `retry` check them again and allow a
nonempty checkpoint only when the latest Batch attempt lost its host or timed
out. Both stop the container from outside, so the last uploaded checkpoint
stands. For other failures, clearing the checkpoint loses saved progress and
the next attempt starts from scratch. To clear a checkpoint deliberately:

```bash
empty=$(mktemp)
aws s3 cp "$empty" "s3://<shared bucket>/<checkpoint key>" --only-show-errors
rm "$empty"
```

With the checkpoint and test interruption intervals both positive, the
rehearsal interrupts the first attempt only after a successful checkpoint
upload. It verifies a nonempty restore on attempt 2. The checkpoint selftest
also compares the resumed output with an uninterrupted control:

```bash
ops/rehearse.sh selftest checkpoint-rehearsal
```
