#!/usr/bin/env bash
# Source this file, then call s3mock_start. It starts a pinned S3Mock container
# with BUCKET created, points the aws CLI at it, and puts fake_aws.py first on
# PATH as `aws`. s3mock_stop removes the container and network.

S3MOCK_IMAGE=adobe/s3mock:5.2.3@sha256:ab01a6946750f451ca215a47e91030695b260e4003b8a5a6201d25029b8fca92
S3MOCK_ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)

s3mock_start() {
  local bucket=$1
  command -v docker >/dev/null || {
    echo 's3mock: docker is required (rebuild the dev container to get it)' >&2
    return 1
  }
  REAL_AWS=$(command -v aws) || { echo 's3mock: aws CLI is required' >&2; return 1; }
  export REAL_AWS
  S3MOCK_STATE=$(mktemp -d)
  S3MOCK_NAME="tessella-s3mock-$$-$RANDOM"
  S3MOCK_NETWORK="$S3MOCK_NAME"
  docker network create "$S3MOCK_NETWORK" >/dev/null
  docker run -d --rm --name "$S3MOCK_NAME" --network "$S3MOCK_NETWORK" \
    -p 127.0.0.1::9090 \
    -e COM_ADOBE_TESTING_S3MOCK_STORE_INITIAL_BUCKETS="$bucket" \
    "$S3MOCK_IMAGE" >/dev/null
  local port
  port=$(docker port "$S3MOCK_NAME" 9090/tcp | head -n 1)
  port=${port##*:}
  local tries=0
  until curl -sf "http://127.0.0.1:${port}/favicon.ico" >/dev/null; do
    (( ++tries < 120 )) || { echo 's3mock: server did not start' >&2; s3mock_stop; return 1; }
    sleep 0.5
  done

  # Path-style addressing: bucket names must not become *.localhost hosts.
  printf '[default]\nregion = us-east-1\ns3 =\n  addressing_style = path\n' \
    >"$S3MOCK_STATE/aws-config"
  mkdir -p "$S3MOCK_STATE/bin"
  ln -s "$S3MOCK_ROOT/ops/tests/fake_aws.py" "$S3MOCK_STATE/bin/aws"
  export AWS_CONFIG_FILE="$S3MOCK_STATE/aws-config"
  export AWS_SHARED_CREDENTIALS_FILE=/dev/null
  export AWS_ACCESS_KEY_ID=test AWS_SECRET_ACCESS_KEY=test AWS_DEFAULT_REGION=us-east-1
  export AWS_ENDPOINT_URL="http://127.0.0.1:${port}"
  export AWS_EC2_METADATA_DISABLED=true AWS_PAGER=
  unset AWS_PROFILE AWS_SESSION_TOKEN
  export FAKE_AWS_ROOT="$S3MOCK_STATE/fake-aws"
  export PATH="$S3MOCK_STATE/bin:$PATH"
  export S3MOCK_NAME S3MOCK_NETWORK S3MOCK_STATE
}

# Arguments for `docker run` that give a container the same S3Mock endpoint.
s3mock_container_args() {
  printf '%s\n' --network "$S3MOCK_NETWORK" \
    -v "$S3MOCK_STATE/aws-config:/etc/s3mock-aws-config:ro" \
    -e AWS_CONFIG_FILE=/etc/s3mock-aws-config \
    -e AWS_ACCESS_KEY_ID=test -e AWS_SECRET_ACCESS_KEY=test \
    -e AWS_DEFAULT_REGION=us-east-1 -e AWS_EC2_METADATA_DISABLED=true \
    -e "AWS_ENDPOINT_URL=http://${S3MOCK_NAME}:9090"
}

s3mock_stop() {
  [[ -n "${S3MOCK_NAME:-}" ]] && docker rm -f "$S3MOCK_NAME" >/dev/null 2>&1
  [[ -n "${S3MOCK_NETWORK:-}" ]] && docker network rm "$S3MOCK_NETWORK" >/dev/null 2>&1
  [[ -n "${S3MOCK_STATE:-}" ]] && rm -rf "$S3MOCK_STATE"
  return 0
}
