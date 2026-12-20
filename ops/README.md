# AWS Batch shard runner: deployment guide

This guide takes you from an AWS account to an audited run. The worked example
uses the [Gilbreath workload](../workloads/gilbreath/): first a 20-shard smoke test
that exercises the retry path, then the 2,000-shard full run. Both use the same
container image but have separate Batch stacks and S3 buckets.

## 1. Check your AWS and GitHub setup

Run the commands from the repository root in one Bash session. You need
[AWS CLI v2](https://docs.aws.amazon.com/cli/latest/userguide/getting-started-install.html)
and Python 3.10+; GitHub builds the image, so you don't need Docker locally.
GitHub repository settings access and permission to dispatch Actions are
required.

### One-time administrator step: the foundation stack

Operators never hold broad AWS permissions. An administrator deploys
[the foundation stack](aws/foundation-stack.yaml) once per account and region.
It creates:

- `TessellaOperator`, a policy attached to the operator group. It can run
  campaigns, and can create, update or delete `tessella-*` stacks **only** by
  handing them to the deploy role.
- `TessellaCfnDeploy`, a role only CloudFormation can use. It can create just
  the resource types these templates use, named `tessella-*`.
- `TessellaRunRoleBoundary`, a permissions boundary on every role the stacks
  create, so no stack can produce a role with more than access to `tessella-*`
  buckets and pushing to the `shard-runner` repository.
- The shared Batch instance role and profile.

As the administrator, in the AWS console for the chosen region, open
**CloudFormation → Create stack → With new resources → Upload a template file**,
choose `ops/aws/foundation-stack.yaml`, name the stack `TessellaFoundation`, keep
the defaults (`OperatorGroupName` must be the operator's IAM group), acknowledge
that it creates IAM resources with custom names, and submit. The operator can't
change this stack. Redeploy it only to grant a new kind of AWS resource.

### Sign in as the operator

Use temporary credentials for the operator, never the root user or access keys.
For an IAM user in a group with `SignInLocalDevelopmentAccess`, run
`aws login --remote --profile tessella` (open the printed link, sign in, and paste
back the code), then `export AWS_PROFILE=tessella`. For IAM Identity Center, use
`aws configure sso` and `aws sso login` instead. Use one AWS account, and the
region where you created the foundation stack, for everything. The foundation
policies only allow stacks, Batch, ECR and logs in that region, and the other
stacks import its exports, which exist only in that region:

```bash
export AWS_REGION=us-east-1 AWS_PAGER=  # the foundation stack's region
aws --version
python3 --version
aws sts get-caller-identity --output table
ACCOUNT_ID=$(aws sts get-caller-identity --query Account --output text)
DEPLOY_ROLE_ARN=$(aws cloudformation list-exports \
  --query "Exports[?Name=='TessellaCfnDeployRoleArn'].Value | [0]" --output text)
printf '%s\n' "$DEPLOY_ROLE_ARN"
```

Confirm the account and identity are the ones you want to use, and that the
deploy role ARN isn't `None` (if it is, the foundation stack is missing or in
another region). Every stack command below passes `--role-arn "$DEPLOY_ROLE_ARN"`;
without it, AWS denies the request. Stack and bucket names must start with
`tessella-`. Stop on command errors unless a step says the result is expected.

**Before deploying:** the [image workflow](../.github/workflows/shard-image.yml)
must already be present on the repository's default branch for the manual
**Run workflow** button to appear. The branch you actually select in the
dispatch must contain the runner and workload files you want to build.
GitHub can't see uncommitted changes. See
[GitHub's manual dispatch requirements](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/manually-run-a-workflow).

### Choose the network

Use an approved VPC in that region and choose subnets in at least two
Availability Zones if available. Workers must reach ECS, ECR (including its S3
image layers), S3, and CloudWatch Logs. Use private subnets with working NAT or
the appropriate service endpoints, or use public subnets with a route to an
internet gateway **and** automatic public IPv4 assignment. Workers need egress
only; the VPC's default security group (all egress, inbound only from itself)
works, and no SSH or inbound rules are needed.

For a sandbox account where public subnets are acceptable, look up the default
VPC. If the lookup succeeds but returns `None`, use an existing suitable VPC or,
if allowed in that account, run `aws ec2 create-default-vpc` and repeat the lookup.
Verify the default subnets and routes if the VPC has been customized.

```bash
aws ec2 describe-vpcs --filters Name=is-default,Values=true \
  --query 'Vpcs[0].VpcId' --output text

VPC_ID='vpc-REPLACE'
aws ec2 describe-subnets --filters "Name=vpc-id,Values=$VPC_ID" \
  --query 'Subnets[].{Subnet:SubnetId,AZ:AvailabilityZone,PublicIP:MapPublicIpOnLaunch}' \
  --output table
SUBNET_IDS='subnet-REPLACE,subnet-REPLACE'
SECURITY_GROUP_ID=$(aws ec2 describe-security-groups \
  --filters "Name=vpc-id,Values=$VPC_ID" Name=group-name,Values=default \
  --query 'SecurityGroups[0].GroupId' --output text)
printf '%s\n' "$SECURITY_GROUP_ID"
```

### Check Spot quota and roles

```bash
aws service-quotas get-service-quota --service-code ec2 --quota-code L-34B43A08 \
  --query 'Quota.{Name:QuotaName,AppliedVCpus:Value}' --output table

aws iam get-role --role-name AWSServiceRoleForEC2Spot --query Role.Arn --output text
aws iam get-role --role-name AWSServiceRoleForEC2SpotFleet --query Role.Arn --output text
```

The quota is for Standard Spot vCPUs in the selected region and is shared with
other Spot usage. The smoke configuration requests 4 vCPUs. Leave room for EC2
instance sizing: Batch can exceed `MaxVcpus` by up to one instance and capacity
isn't guaranteed. In **Service Quotas → Amazon EC2 → All Standard Spot Instance
Requests**, request an increase if needed for your planned full-run concurrency.
See [EC2 Spot quotas](https://docs.aws.amazon.com/AWSEC2/latest/UserGuide/using-spot-limits.html).

If a role lookup returns `NoSuchEntity`, create **only** the missing role:
`aws iam create-service-linked-role --aws-service-name spot.amazonaws.com` for
EC2 Spot, or `aws iam create-service-linked-role --aws-service-name spotfleet.amazonaws.com`
for Spot Fleet. For `AccessDenied`, have your AWS administrator check the
prerequisite rather than assuming the role is missing. These are account-level
roles [required for Spot fleets](https://docs.aws.amazon.com/batch/latest/userguide/spot_fleet_IAM_role.html).

## 2. Deploy ECR and publish the image

Set `BUILD_BRANCH` to the exact GitHub branch you will dispatch (just the branch
name, without `refs/heads/`). The publisher role is restricted to the repository
and branch you specify below.

The numeric IDs are part of GitHub's immutable OIDC subject. Look up `owner.id`
and `id` at `https://api.github.com/repos/<owner>/<repository>` for the repository
that will run the workflow, and use them for `REPO_OWNER_ID` and `REPO_ID`.

```bash
REPO_OWNER='REPLACE-WITH-OWNER'
REPO_OWNER_ID='REPLACE-WITH-NUMERIC-OWNER-ID'
REPO_NAME='REPLACE-WITH-REPOSITORY'
REPO_ID='REPLACE-WITH-NUMERIC-REPOSITORY-ID'
BUILD_BRANCH='REPLACE-WITH-BRANCH'
IMAGE_STACK=tessella-shard-image

aws iam list-open-id-connect-providers \
  --query "OpenIDConnectProviderList[?ends_with(Arn, '/token.actions.githubusercontent.com')].Arn | [0]" \
  --output text
```

If the lookup returned an ARN, paste it below, keep `CREATE_OIDC_PROVIDER=false`,
and check that `aws iam get-open-id-connect-provider --open-id-connect-provider-arn "$OIDC_ARN"`
lists `sts.amazonaws.com` in `ClientIDList` before deploying. If the lookup
succeeded and returned `None`, use `CREATE_OIDC_PROVIDER=true` and `OIDC_ARN=''`.

```bash
CREATE_OIDC_PROVIDER=false
OIDC_ARN='REPLACE-WITH-EXISTING-ARN'
```

Deploy [the image stack](aws/image-stack.yaml) once. Keep it between campaigns.

```bash
aws cloudformation deploy --stack-name "$IMAGE_STACK" \
  --template-file ops/aws/image-stack.yaml --capabilities CAPABILITY_IAM \
  --role-arn "$DEPLOY_ROLE_ARN" --no-fail-on-empty-changeset \
  --parameter-overrides "RepositoryOwner=$REPO_OWNER" \
    "RepositoryOwnerId=$REPO_OWNER_ID" "RepositoryName=$REPO_NAME" \
    "RepositoryId=$REPO_ID" \
    "AllowedRef=refs/heads/$BUILD_BRANCH" "CreateOidcProvider=$CREATE_OIDC_PROVIDER" \
    "ExistingOidcProviderArn=$OIDC_ARN"

stack_output() {
  local value
  value=$(aws cloudformation describe-stacks --stack-name "$1" \
    --query "Stacks[0].Outputs[?OutputKey=='$2'].OutputValue | [0]" \
    --output text) || return
  if [[ -z "$value" || "$value" == None ]]; then
    printf 'Missing output %s on stack %s\n' "$2" "$1" >&2
    return 1
  fi
  printf '%s\n' "$value"
}

PUBLISHER_ROLE_ARN=$(stack_output "$IMAGE_STACK" PublisherRoleArn)
REPOSITORY_URI=$(stack_output "$IMAGE_STACK" RepositoryUri)
ECR_REPOSITORY=${REPOSITORY_URI##*/}
printf 'AWS_ROLE_ARN=%s\nAWS_REGION=%s\nECR_REPOSITORY=%s\n' \
  "$PUBLISHER_ROLE_ARN" "$AWS_REGION" "$ECR_REPOSITORY"
```

1. On GitHub, go to **Settings → Secrets and variables → Actions → Variables**
   and add the three printed values as repository variables. Do not add AWS
   access keys; the workflow uses OIDC.
2. Go to **Actions → Build shard runner image → Run workflow**. Select
   `BUILD_BRANCH`, enter `gilbreath` for `workload`, and dispatch.
3. Wait for success. Open the run's commit and copy the full commit SHA. The
   **Record image digest** step also prints the digest URI. The workflow reuses
   the existing immutable tag if you dispatch the same workload and commit again.

```bash
BUILD_SHA='REPLACE-WITH-FULL-WORKFLOW-COMMIT-SHA'
IMAGE_DIGEST=$(aws ecr describe-images --repository-name "$ECR_REPOSITORY" \
  --image-ids "imageTag=gilbreath-$BUILD_SHA" \
  --query 'imageDetails[0].imageDigest' --output text)
IMAGE_URI="$REPOSITORY_URI@$IMAGE_DIGEST"
printf '%s\n' "$IMAGE_URI"
```

The URI must match the one printed by the workflow and end in `@sha256:…`.
Don't deploy `latest` or use the SHA of a different local checkout.
If GitHub can't assume the publisher role, check the exact branch, repository,
and OIDC provider. If CloudFormation fails to deploy, look at the first failed
resource under the stack's **Events** tab before retrying.

## 3. Deploy and prove the smoke run

The [Batch stack](aws/batch-stack.yaml) creates a Spot compute environment,
queue, job definition, and versioned bucket. The worker role can read only this
run's prefix and write only its `shards/` keys. Each stack needs a globally
unique bucket name, **including after deletion**, because buckets are retained.

Define these helpers once. They use the settings for the current campaign.

```bash
deploy_run() {
  aws cloudformation deploy --stack-name "$RUN_STACK" \
    --template-file ops/aws/batch-stack.yaml --capabilities CAPABILITY_IAM \
    --role-arn "$DEPLOY_ROLE_ARN" --no-fail-on-empty-changeset \
    --parameter-overrides "BucketName=$BUCKET_NAME" "RunId=$RUN_ID" \
      "ImageUri=$IMAGE_URI" "ShardCommand=$SHARD_CMD" "MaxVcpus=$MAX_VCPUS" \
      "SubnetIds=$SUBNET_IDS" "SecurityGroupId=$SECURITY_GROUP_ID" \
      "AttemptTimeoutSeconds=$ATTEMPT_TIMEOUT" "AlertEmail=$ALERT_EMAIL" || return

  JOB_QUEUE=$(stack_output "$RUN_STACK" JobQueue) || return
  JOB_DEFINITION=$(stack_output "$RUN_STACK" JobDefinition) || return
  S3_BASE=$(stack_output "$RUN_STACK" S3Base) || return
  COMPUTE_ENVIRONMENT=$(stack_output "$RUN_STACK" ComputeEnvironment) || return
  export JOB_QUEUE JOB_DEFINITION S3_BASE SHARD_CMD

  mkdir -p "$RUN_DIR" || return
  python3 ops/make_manifest.py --run-id "$RUN_ID" --n-shards "$N_SHARDS" \
    --build-sha "$BUILD_SHA" --image "$IMAGE_URI" --command-template "$SHARD_CMD" \
    --expected-count "$EXPECTED_COUNT" --output "$RUN_DIR/manifest.json" || return
  aws s3 cp "$RUN_DIR/manifest.json" "$S3_BASE/manifest.json"
}

audit_run() {
  python3 ops/verify_run.py --s3-base "$S3_BASE" --manifest "$RUN_DIR/manifest.json" \
    --output-dir "$RUN_DIR/audit" --upload-results
}
```

Set the smoke configuration and deploy. This creates 20 shards that cover the
entire small workload, so both exact gates can pass.

```bash
RUN_ID="smoke-$(date -u +%Y%m%d-%H%M%S)"
RUN_STACK="tessella-$RUN_ID"
SMOKE_STACK="$RUN_STACK"
BUCKET_NAME="tessella-$ACCOUNT_ID-$AWS_REGION-$RUN_ID"
RUN_DIR="$HOME/tessella-runs/$RUN_ID"
SHARD_CMD='SYM=1 ./gilx 4 6 {shard_id} 20'
N_SHARDS=20
EXPECTED_COUNT=1024
MAX_VCPUS=4
ATTEMPT_TIMEOUT=0
ALERT_EMAIL=''

unset FAIL_SHARDS SHARD_COUNT_KEY SHARD_VALIDATE_CMD
deploy_run
```

After a successful deploy, confirm the compute environment is `ENABLED` and
`VALID`. It starts at zero instances until you submit a job.

```bash
aws batch describe-compute-environments --compute-environments "$COMPUTE_ENVIRONMENT" \
  --query 'computeEnvironments[0].{State:state,Status:status,Reason:statusReason}' \
  --output table
bash ops/aws/submit.sh smoke
```

Copy the printed `jobId`. Watch the job in **AWS Batch → Jobs**, or run this
command as needed:

```bash
JOB_ID='REPLACE-WITH-JOB-ID'
aws batch describe-jobs --jobs "$JOB_ID" \
  --query 'jobs[0].{Status:status,Reason:statusReason,Children:arrayProperties.statusSummary,Exit:container.exitCode,Log:container.logStreamName}' \
  --output json
```

Wait until the parent is terminal. It should be `FAILED` because the helper
deliberately fails shard 3. Now run `audit_run`. It should exit **1**, report
19 `ok`, and print a retry submission command for shard 3. If anything else
failed, diagnose it before retrying; the Batch child job details include the
exit reason and a link to the CloudWatch log.

```bash
RETRY_URI='REPLACE-WITH-S3-URI-FROM-AUDIT'
bash ops/aws/submit.sh retry "$RETRY_URI"
```

Wait for the new job ID to reach `SUCCEEDED`, then run `audit_run` again.
Require **20 `ok`, no retries, exact volume `1`, count `1024`, and gates
`passed`** before continuing. The single-shard retry is an ordinary Batch job
so it doesn't have an array parent.

Save the smoke archive and tear down its compute stack before deploying the full
run. Keep the image stack. After the jobs finish and EC2 instances scale to zero:

```bash
aws s3 sync "$S3_BASE/" "$RUN_DIR/archive/"
aws cloudformation delete-stack --stack-name "$SMOKE_STACK" --role-arn "$DEPLOY_ROLE_ARN"
aws cloudformation wait stack-delete-complete --stack-name "$SMOKE_STACK"
```

## 4. Deploy and run the full campaign

Reuse `IMAGE_URI`, the VPC, and the subnets. Use a new run ID, bucket, and
Batch stack. Set the example `MAX_VCPUS` to a concurrency you are willing to pay
for and that fits your available Spot quota. This controls concurrency, not the
total shard count or total spend. If you enable alerts by setting `ALERT_EMAIL`,
the stack creates an **account-wide** monthly budget with a default of USD 200
and alerts at 50% and 100%; confirm the subscription. Alerts are not a spending
cap. `ATTEMPT_TIMEOUT=0` disables timeouts. If you set a timeout, it must be at
least 60 seconds; base it on representative full-workload shard timings, not
the small smoke run.

```bash
RUN_ID="c8-$(date -u +%Y%m%d-%H%M%S)"
RUN_STACK="tessella-$RUN_ID"
BUCKET_NAME="tessella-$ACCOUNT_ID-$AWS_REGION-$RUN_ID"
RUN_DIR="$HOME/tessella-runs/$RUN_ID"
SHARD_CMD='SYM=1 ./gilx 8 20 {shard_id} 2000'
N_SHARDS=2000
EXPECTED_COUNT=68719476736
MAX_VCPUS=4
ATTEMPT_TIMEOUT=0
ALERT_EMAIL=''

deploy_run
```

After it succeeds, check the new compute environment is `ENABLED` and `VALID`
using the same status command as for smoke. The helper has loaded the **new**
queue, job definition, and S3 base; don't reuse the smoke stack's values.

```bash
bash ops/aws/submit.sh full "$N_SHARDS"
```

Record the job ID and wait for the parent to reach `SUCCEEDED` or `FAILED`.
Run `audit_run`. If the audit lists failed or missing shards, diagnose the
failures, then submit only the latest printed retry-list URI using the retry
command above. Wait for those jobs to finish before auditing again. Avoid
submitting overlapping retries. If the job is stuck in `RUNNABLE`, check the
queue's status reason and EC2 Spot quota/capacity in your region; running more
copies won't help. To stop an active array, use
`aws batch terminate-job --job-id "$JOB_ID" --reason 'Operator stopped run'`
with that campaign's actual parent job ID.

The full run is complete only when the audit exits **0**, reports **2,000
`ok`**, and passes both gates: exact volume `1` and count `68719476736`.
If all shards are `ok` but a gate fails, inspect the summary rather than
submitting an empty retry list. The local `audit/summary.json` records the
outcome; the successful audit's `merge.txt` in S3 contains the exact result.
Each audit writes a separate `result/audits/<audit-id>/` prefix in S3.

### Resume monitoring or retries from a new terminal

Refresh your AWS login and select the same account and region. Re-enter
`DEPLOY_ROLE_ARN`, the `stack_output` and `audit_run` helper definitions above,
then restore the
existing run's settings. Don't redeploy or resubmit the original array just
because you closed the terminal.

```bash
RUN_ID='REPLACE-WITH-EXISTING-RUN-ID'
RUN_STACK="tessella-$RUN_ID"
RUN_DIR="$HOME/tessella-runs/$RUN_ID"
JOB_QUEUE=$(stack_output "$RUN_STACK" JobQueue)
JOB_DEFINITION=$(stack_output "$RUN_STACK" JobDefinition)
S3_BASE=$(stack_output "$RUN_STACK" S3Base)
mkdir -p "$RUN_DIR"
aws s3 cp "$S3_BASE/manifest.json" "$RUN_DIR/manifest.json"
SHARD_CMD=$(python3 -c 'import json, sys; print(json.load(sys.stdin)["command_template"])' \
  < "$RUN_DIR/manifest.json")
unset FAIL_SHARDS SHARD_COUNT_KEY SHARD_VALIDATE_CMD
export JOB_QUEUE JOB_DEFINITION S3_BASE SHARD_CMD
```

Find the existing job in the Batch console. After it finishes, use `audit_run`
to check completion or get the current retry URI.

## 5. Archive and tear down

After the final audit, copy the full S3 run prefix locally. Check the archive
has the expected 2,000 shard outputs and the successful audit's `summary.json`
and `merge.txt` before removing any AWS data.

```bash
aws s3 sync "$S3_BASE/" "$RUN_DIR/archive/"
# After jobs are terminal and the compute environment has scaled to zero:
aws cloudformation delete-stack --stack-name "$RUN_STACK" --role-arn "$DEPLOY_ROLE_ARN"
aws cloudformation wait stack-delete-complete --stack-name "$RUN_STACK"
```

- Check EC2 and AWS Batch in the selected region for leftover resources from the
  campaign. The stack doesn't own your VPC, subnets, or NAT gateways.
- The bucket is intentionally retained. To delete it later, use the S3 console
  to empty the **specific campaign bucket** (including object versions and delete
  markers) and then delete it. `aws s3 rm --recursive` does not remove all versions.
- The `/aws/batch/job` log group can be shared with other jobs. Keep it or manage
  the campaign's streams and retention; don't delete shared logs.
- Keep the image stack for future campaigns. If you remove it, its ECR
  repository is retained and still incurs storage charges while images remain.
  Remove it separately only after checking no other runs need it. If the stack
  created the OIDC provider, verify no other roles depend on it before deleting
  the stack. Leave shared providers and the account-level Spot roles alone.

## Using another workload

The [image workflow](../.github/workflows/shard-image.yml) builds the shared
[Dockerfile](Dockerfile) for `linux/amd64`, with `ops/` as the main context and
`workloads/<name>/` as the named context. Each workload needs:

- A `Makefile` with `clean` and `install` targets. `install` must honor `PREFIX`
  and install executables in `$(PREFIX)/bin`.
- `build-packages.txt` and `runtime-packages.txt`, listing any additional Ubuntu
  packages one per line. Either list may be empty.

The common image installs the workload at `/opt/workload` with
`/opt/workload/bin` on `PATH` and as the working directory. Workload-specific
Dockerfiles are not supported. To test an image locally from the repository root
if you have Docker Buildx:

```bash
docker buildx build --platform linux/amd64 --file ops/Dockerfile \
  --build-context workload=workloads/gilbreath --tag shard-runner:gilbreath --load ops/
```

Provide your own command template and shard count. The manifest's seed is
derived from `--seed-base` plus the shard ID; the Gilbreath example doesn't
consume the seed. The worker skips an existing output only if its checksum
matches and it passes validation. Failed outputs are not completion markers.
Exit 1 is a shard failure; exit 2 is an infrastructure failure eligible for
Batch retry. Spot reclamation is also retried.

The default verifier checks every output against its `.sha256`, sums the exact
`vol` and `c` values, requires total volume 1, and checks the expected count if
configured. To use a different metric name, set `ShardCountKey` on the stack
and `--count-key` on the manifest. For a different output contract, configure
`ShardValidateCommand` on the stack and use `--skip-exact-gates` with an
appropriate `--gate-cmd` in the audit. Optional hooks such as
`--merge-cmd 'sumq {outs}'` receive output paths as arguments, not shell code.
