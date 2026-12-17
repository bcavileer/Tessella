#!/usr/bin/env bash
set -euo pipefail

sudo chown node node_modules
echo "[app-setup] Installing npm dependencies."
npm ci --no-progress --no-fund

echo "[app-setup] Installing Playwright Chromium and system dependencies."
npx playwright install --with-deps chromium
echo "Playwright Chromium installed."
