# AWS Batch setup and image publishing

The [operator runbook](README.md) assumes the AWS foundation and image stacks
are already configured. The [Batch template](aws/batch-stack.yaml) deploys
once per run, in the region's default VPC and subnets with outbound access.

## Foundation stack (administrator)

In **CloudFormation → Create stack**, upload
[foundation-stack.yaml](aws/foundation-stack.yaml) with no parameters, name
the stack `TessellaFoundation`, acknowledge that it creates named IAM
resources, and submit. The IAM group `TessellaOperators` must already exist;
the stack attaches the operator policy to it and creates the shared bucket
and the log group for Spot and Batch events.

Delete the run and image stacks before deleting the foundation; they import
its exports and are deleted through its deploy role. The shared bucket and
event log are retained. Recreating the foundation does not adopt them.
To see spend per run in Cost Explorer, activate `TessellaRun` under
**Billing → Cost allocation tags** once the tag appears.

## Operator sign-in

Use temporary credentials, such as `aws login` or IAM Identity Center, in
the foundation's region:

```bash
export AWS_REGION=us-east-1 AWS_PAGER=
aws sts get-caller-identity
aws cloudformation list-exports --query "Exports[?starts_with(Name, 'Tessella')].Name"
```

The exports must include `TessellaSharedBucketName`. The Standard Spot vCPU
quota (`L-34B43A08`) should cover the largest `max_vcpus` plus one instance.
Batch needs `AWSServiceRoleForEC2Spot` and `AWSServiceRoleForEC2SpotFleet`.
If an administrator's `aws iam get-role` reports `NoSuchEntity`, create the
missing role with `aws iam create-service-linked-role --aws-service-name
spot.amazonaws.com` or `spotfleet.amazonaws.com`.

## Image stack and GitHub variables

Deploy [image-stack.yaml](aws/image-stack.yaml) in the foundation's region.
Get the owner and repository numeric IDs from
`https://api.github.com/repos/<owner>/<repository>`. The publisher role
trusts the repository using GitHub's
[immutable OIDC subject](https://docs.github.com/en/actions/reference/security/oidc#immutable-subject-claims).
If `aws iam list-open-id-connect-providers` shows the
`token.actions.githubusercontent.com` provider, supply its ARN as shown;
otherwise use `CreateOidcProvider=true` and omit `ExistingOidcProviderArn`.

```bash
aws cloudformation deploy --stack-name tessella-shard-image \
  --template-file ops/aws/image-stack.yaml --capabilities CAPABILITY_IAM \
  --role-arn "$(aws cloudformation list-exports \
    --query "Exports[?Name=='TessellaCfnDeployRoleArn'].Value" --output text)" \
  --parameter-overrides RepositoryOwner=OWNER RepositoryOwnerId=OWNER_ID \
    RepositoryName=REPOSITORY RepositoryId=REPO_ID CreateOidcProvider=false \
    ExistingOidcProviderArn=ARN
aws cloudformation describe-stacks --stack-name tessella-shard-image \
  --query 'Stacks[0].Outputs'
```

Under **GitHub → Settings → Secrets and variables → Actions → Variables**,
set `AWS_ROLE_ARN` (`PublisherRoleArn` from the stack outputs), `AWS_REGION`,
and `ECR_REPOSITORY` (`shard-runner`).

## Publish a workload image

The [image workflow](../.github/workflows/shard-image.yml) builds, tests,
rehearses and publishes on pushes to `main` that change `ops/`, `workloads/`
or the workflow. On another branch use **Actions → Build shard runner image →
Run workflow**, select the branch, and enter the workload name or leave it
blank for all workloads with a rehearsal profile. The workflow must exist
on the default branch and the selected branch must contain the desired
version. Tags are `<workload>-<commit>` and are never overwritten.

## Delete a run stack

After all jobs finish and results are fetched, substitute the run name:

```bash
aws cloudformation delete-stack --stack-name tessella-run-RUN \
  --role-arn "$(aws cloudformation list-exports \
    --query "Exports[?Name=='TessellaCfnDeployRoleArn'].Value" --output text)"
```

S3 keeps run data. Rejected outputs expire after 14 days, superseded object
versions after 30, and abandoned uploads after 7.
