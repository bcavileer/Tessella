#!/usr/bin/env bash
set -uo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root"

printf '[devcontainer] Starting app and Lean setup concurrently.\n'

(
  set -o pipefail
  bash .devcontainer/setup-app.sh 2>&1 | sed -u 's/^/[app] /'
) &
app_pid=$!

(
  set -o pipefail
  bash .devcontainer/setup-lean.sh 2>&1 | sed -u 's/^/[lean] /'
) &
lean_pid=$!

if wait "$app_pid"; then
  app_status=0
else
  app_status=$?
fi

if wait "$lean_pid"; then
  lean_status=0
else
  lean_status=$?
fi

if (( app_status != 0 || lean_status != 0 )); then
  printf '[devcontainer] Setup failed (app exit code %d, Lean exit code %d).\n' \
    "$app_status" "$lean_status" >&2
  exit 1
fi

if [[ "${LEAN_SETUP_MODE:-full}" == "none" ]]; then
  TESSELLA_ARTIFACT_FETCH_ONLY=1 npm run ensure:lean-artifacts -- --all
  artifact_status=$?
  if (( artifact_status != 0 )); then
    printf '[devcontainer] Fetch-only artifact setup failed (exit code %d).\n' \
      "$artifact_status" >&2
    exit "$artifact_status"
  fi
fi

printf '[devcontainer] App and Lean setup completed.\n'
