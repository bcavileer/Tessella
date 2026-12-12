#!/bin/sh
# Download prebuilt Mathlib files for every Mathlib module this project
# imports, so `lake build` does not compile Mathlib from source.
set -eu
cd "$(dirname "$0")"

modules=$(grep -rhoE '^(public +)?(meta +)?import +Mathlib(\.[A-Za-z0-9_]+)*' \
  --include='*.lean' --exclude-dir=.lake . | awk '{print $NF}' | sort -u)

# With no arguments the cache tool downloads all of Mathlib.
if [ -z "$modules" ]; then
  echo "No Mathlib imports found; nothing to download."
  exit 0
fi

echo "Downloading prebuilt Mathlib for:" $modules
# Retry so a brief network hiccup does not fail the build.
for attempt in 1 2 3; do
  # shellcheck disable=SC2086
  lake exe cache get $modules && exit 0
  [ "$attempt" -lt 3 ] || break
  echo "Mathlib download attempt $attempt failed; retrying in $((attempt * 15))s" >&2
  sleep $((attempt * 15))
done
exit 1
