#!/usr/bin/env bash
set -euo pipefail

sudo chown node node_modules
npm ci --no-progress --no-fund

playwright_log="$(mktemp)"
trap 'rm -f "$playwright_log"' EXIT

if ! npx playwright install --with-deps chromium >"$playwright_log" 2>&1; then
  cat "$playwright_log" >&2
  exit 1
fi

echo "Playwright Chromium installed."
