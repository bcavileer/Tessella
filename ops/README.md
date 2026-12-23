# AWS Batch shard runner

The shard runner splits a computation into independent shards, runs them on AWS
Batch (Spot by default), and audits every output before a final gate combines
them. It is workload-neutral. A workload under `workloads/<name>/` supplies the
programs and a run profile; [the test workload](../workloads/selftest/) is the
example used throughout.

The pieces:

- [worker.sh](worker.sh) runs one shard in the container, validates its output,
  and uploads the output, its log and its metadata (checksum, build, command).
- [verify_run.py](verify_run.py) audits a run: it checks every shard against the
  manifest, runs the validator again, and runs the gate when all shards pass. It
  runs as the run's finalize job.
- [rehearse.sh](rehearse.sh) runs a profile end to end, locally, against S3Mock.
- [run.py](run.py) deploys, submits, retries, finalizes, inspects and fetches
  runs.
- [The foundation stack](aws/foundation-stack.yaml) holds everything shared:
  operator and deploy permissions, the shared bucket, and the log group for
  Spot and Batch events.
- [The image stack](aws/image-stack.yaml) holds the ECR repository and the role
  GitHub Actions uses to publish to it.
- [The Batch stack](aws/batch-stack.yaml) is deployed once per run.

## Workload contract

A workload directory contains:

- A `Makefile` with `clean`, `install` and `check` targets. `install` honours
  `PREFIX` and puts executables in `$(PREFIX)/bin`. `check` runs known-answer
  tests against the installed programs; it runs during the image build, in the
  image that is published.
- `build-packages.txt` and `runtime-packages.txt`, listing extra Ubuntu packages
  one per line. Either may be empty.
- `runs/rehearsal.json`, a small profile that finishes in minutes. CI rehearses
  it on every build, and every published image must pass it before a run can
  be deployed.

A profile has these fields:

| Field | Meaning |
| --- | --- |
| `workload` | The directory name under `workloads/` |
| `shard_count` | Number of shards; `{shard_count}` in commands expands to it |
| `command` | The shard command; must contain `{shard_id}`. Writes the result to stdout and progress to stderr |
| `validator` | Shell command that exits 0 when `$SHARD_OUT` is a valid output |
| `gate` | Command run once over all outputs. `{outs}` (a separate word) expands to the output paths, `{result_dir}` to a directory for its results |
| `preflight_command` | A quick shard command, run once before the array starts; must contain `{shard_id}` (shard 0) |
| `vcpus`, `memory_mib` | Per-shard resources |
| `max_vcpus` | Concurrency ceiling for the compute environment |
| `capacity_type` | `SPOT` or `EC2` |
| `attempts` | Batch attempts per shard (1–10) |
| `attempt_timeout_seconds` | Per-attempt timeout, at least 60 |
| `instance_types` | Each type must fit exactly one shard; `run.py` refuses others |
| `interrupt_after_seconds` | When nonzero, every shard's first attempt is interrupted after this many seconds. With checkpointing enabled, the worker waits for a successful upload first. Use it in rehearsals; set it to 0 for real runs |
| `checkpoint_seconds` | Optional; defaults to `0` (off). When positive, the worker restores and periodically uploads workload state at `SHARD_CHECKPOINT_FILE` |

Choose the shard count from the rehearsal's timing so that one shard runs in
under 30 minutes, and set `attempt_timeout_seconds` to about twice the expected
shard time. Both positive interval settings must be at most half of
`attempt_timeout_seconds`. Short shards lose little work to a Spot reclaim.

The worker exits 0 on success, 1 when the shard command or validator fails (not
retried), 2 on an infrastructure failure (retried by Batch), 3 on a
configuration error (not retried), and 4 when it could not discard a failed
checkpoint (not retried). Batch also retries when it loses the host. Rejected
outputs are kept under `rejected/` for 14 days.

### Using checkpoints

Checkpointing is opt-in. With `checkpoint_seconds` omitted or zero, the worker
does no checkpoint reads or writes, and existing workloads work unchanged.
When enabled, the worker exposes a temporary path as `SHARD_CHECKPOINT_FILE`.
It stores the file under `checkpoints/<run>/`, separate from shard outputs,
normal fetches and audits. Current checkpoints expire after 14 days; replaced
versions expire after one day.

A workload should treat a missing or empty file as a fresh start. It must check
that saved state is intact and belongs to the exact shard and computation;
bad or unrelated state should be reported to stderr and ignored, not fail the
shard. Write updates to a temporary file in the same directory, flush them to
disk, and atomically rename the file over the previous checkpoint. The worker
uploads a stable copy only when its contents change. A resumed run must produce
the same output bytes as an uninterrupted run.

On command or validation failure, the worker overwrites the key with an empty
object so a retry does not resume invalid state. It retries that overwrite
three times with short backoff. If all attempts fail, it preserves rejected
output where possible and exits 4. `ops/run.py status <run> --why` displays
nonempty or unverified checkpoint state and its exact S3 key. `ops/run.py retry`
rechecks that state live and refuses unsafe retries. A nonempty checkpoint is
resumable when the latest Batch attempt records a host loss; otherwise clear
the named key before retrying. If Batch no longer has the last attempt's
outcome, clearing a nonempty key loses that shard's saved progress, and its
next attempt starts from scratch.

To clear a checkpoint, use the exact key reported by `status --why`:

```bash
empty=$(mktemp)
aws s3 cp "$empty" "s3://<shared bucket>/<checkpoint key>" --only-show-errors
rm "$empty"
```

When both intervals are positive, the first-attempt rehearsal hook interrupts
only after a checkpoint upload succeeds. The worker never falls back to a
timer-only interruption if no checkpoint was uploaded. The rehearsal is
bounded by `attempt_timeout_seconds` and fails if it cannot prove a nonempty
restore on attempt 2. The dedicated selftest also compares resumed shard
outputs byte for byte with an uninterrupted control.

## One-time setup

### Foundation stack (administrator)

An administrator creates the foundation stack in the region where Batch will
run. The template takes **no parameters**. In **CloudFormation → Create stack**,
upload [foundation-stack.yaml](aws/foundation-stack.yaml), name the stack
`TessellaFoundation`, acknowledge that it creates named IAM resources, and
submit.

The stack attaches the operator policy to the IAM group `TessellaOperators`,
which must already exist; operators are the users in that group. It creates the
shared bucket and the event log group under generated names.

Before deleting the foundation, delete the run and image stacks: they import
its exports and are deleted through its deploy role. The shared bucket and the
event log are kept. Creating the foundation again makes a new, empty bucket and
log; it does not adopt the old ones.

To see spend per run in Cost Explorer, activate the `TessellaRun` cost
allocation tag under **Billing → Cost allocation tags** once it has appeared on
a run's resources.

### Operator sign-in

Use temporary credentials, such as `aws login` or IAM Identity Center, in the
foundation stack's region:

```bash
export AWS_REGION=us-east-1 AWS_PAGER=
aws sts get-caller-identity
aws cloudformation list-exports --query "Exports[?starts_with(Name, 'Tessella')].Name"
```

The exports must include `TessellaSharedBucketName`; if not, the foundation
stack is missing or in another region.

Check the Standard Spot vCPU quota (`L-34B43A08`) covers the largest
`max_vcpus` you plan to use, plus one instance. Batch needs the
`AWSServiceRoleForEC2Spot` and `AWSServiceRoleForEC2SpotFleet` service-linked
roles. If `aws iam get-role` reports `NoSuchEntity` for either, create it with
`aws iam create-service-linked-role --aws-service-name spot.amazonaws.com` or
`spotfleet.amazonaws.com`.

### Image stack and GitHub variables

Deploy the image stack in the same AWS region as the foundation. It needs
the repository's owner and name with their numeric IDs (from
`https://api.github.com/repos/<owner>/<repository>`), and whether to create the
GitHub OIDC provider. The role trusts any branch of only that repository, using
GitHub's [immutable OIDC subject](https://docs.github.com/en/actions/reference/security/oidc#immutable-subject-claims),
so a later repository reusing the same names cannot assume it. Pass
`CreateOidcProvider=true` only if
`aws iam list-open-id-connect-providers` shows no
`token.actions.githubusercontent.com` provider; otherwise pass its ARN as
`ExistingOidcProviderArn`.

```bash
aws cloudformation deploy --stack-name tessella-shard-image \
  --template-file ops/aws/image-stack.yaml --capabilities CAPABILITY_IAM \
  --role-arn "$(aws cloudformation list-exports \
    --query "Exports[?Name=='TessellaCfnDeployRoleArn'].Value" --output text)" \
  --parameter-overrides RepositoryOwner=OWNER RepositoryOwnerId=OWNER_ID \
    RepositoryName=REPOSITORY RepositoryId=REPOSITORY_ID \
    CreateOidcProvider=false \
    ExistingOidcProviderArn=ARN
aws cloudformation describe-stacks --stack-name tessella-shard-image \
  --query 'Stacks[0].Outputs'
```

In **GitHub → Settings → Secrets and variables → Actions → Variables**, set
`AWS_ROLE_ARN` (the `PublisherRoleArn` output), `AWS_REGION` and
`ECR_REPOSITORY` (`shard-runner`).

## Building an image

[The image workflow](../.github/workflows/shard-image.yml) builds, tests,
rehearses and publishes images on pushes to `main` that touch `ops/`,
`workloads/`, or the workflow itself. Other branch pushes do not run the
workflow.

To publish on demand, go to **Actions → Build shard runner image → Run
workflow**, select any branch, and run it. Leave the workload blank to build,
test, rehearse and publish all workloads with a rehearsal profile, or enter
one workload name. The workflow must exist on the default branch before it
can be run manually, and the selected branch must include the updated
workflow. Published tags are `<workload>-<commit>` and are never overwritten.

Before pushing, rehearse locally. This needs Docker; the development container
provides it.

```bash
python3 -m unittest ops.tests.test_ops
ops/tests/test_worker.sh
ops/rehearse.sh selftest rehearsal
ops/rehearse.sh selftest checkpoint-rehearsal
```

## Running

Run names are 1–40 lowercase letters, digits and hyphens, and are single-use:
each run's log group outlives its stack. The working tree must be clean and its
commit published.

**Rehearse the published image.** Deploy refuses an image without a passing
rehearsal of that exact digest:

```bash
repo=$(aws cloudformation list-exports \
  --query "Exports[?Name=='TessellaImageRepositoryName'].Value" --output text)
digest=$(aws ecr describe-images --repository-name "$repo" \
  --image-ids "imageTag=selftest-$(git rev-parse HEAD)" \
  --query 'imageDetails[0].imageDigest' --output text)
uri=$(aws ecr describe-repositories --repository-names "$repo" \
  --query 'repositories[0].repositoryUri' --output text)
ops/rehearse.sh selftest rehearsal --image "$uri@$digest"
```

**Deploy and submit.** `deploy` checks that each instance type fits the shard,
writes the run's manifest once, and deploys `tessella-run-<run>`. Workers run
in the region's default VPC, in its default subnets and security group; they
need outbound access only. Deploying
again with a different definition is refused. `submit` sends the preflight job,
then the shard array, which waits for the preflight to succeed.

```bash
ops/run.py deploy workloads/selftest/runs/rehearsal.json selftest-1
ops/run.py submit selftest-1
```

**Watch.** `status` prints one line per shard: state, attempts, elapsed time,
the last reason, and the log stream. With `--why`, it uses the foundation's event
log to distinguish a recorded Spot reclaim from other host losses. Shard
logs are in the `/tessella/runs/<run>` log group, and each attempt starts with a
header naming the shard, attempt, build and resources.

```bash
ops/run.py status selftest-1 --why
```

**Audit and retry.** When the array has finished, `finalize` runs the audit as a
Batch job. Each audit writes `result/audits/<audit-id>/summary.json` and a
retry list. `retry` resubmits the newest audit's retry list, or the one named
with `--audit`. Repeat until an audit passes.

```bash
ops/run.py finalize selftest-1
ops/run.py retry selftest-1
```

**Repair.** To recompute some shards of an earlier run, for example after
fixing a bug that affected only them, deploy a new run that copies the other
shards and records where they came from:

```bash
ops/run.py deploy workloads/selftest/runs/rehearsal.json selftest-2 \
  --repair-of selftest-1 --rerun 1,3
ops/run.py submit selftest-2
```

**Fetch and tear down.** Everything a run produced is under
`s3://<shared bucket>/runs/<run>/`. Fetch it, then delete the run's stack once
its jobs have finished:

```bash
ops/run.py fetch selftest-1 ~/tessella-runs/selftest-1
aws cloudformation delete-stack --stack-name tessella-run-selftest-1 \
  --role-arn "$(aws cloudformation list-exports \
    --query "Exports[?Name=='TessellaCfnDeployRoleArn'].Value" --output text)"
```

The shared bucket keeps run data. Its lifecycle rules expire rejected outputs
after 14 days, superseded object versions after 30, and abandoned uploads after
7.
