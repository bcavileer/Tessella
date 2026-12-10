#!/usr/bin/env bash
set -euo pipefail

sudo chown node node_modules
npm ci
npx playwright install --with-deps chromium
npx -y -p @playwright/mcp@latest playwright install chromium
