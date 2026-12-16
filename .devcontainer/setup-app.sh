#!/usr/bin/env bash
set -euo pipefail

sudo chown node node_modules
npm ci
npx playwright install --with-deps chromium
# MCP uses its own pinned Playwright revision, so install its matching browser.
npx -y -p @playwright/mcp@0.0.87 playwright install chromium
