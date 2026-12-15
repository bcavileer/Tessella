import { defineConfig } from '@playwright/test';

const externalBase = process.env.E2E_BASE_URL;
const baseURL = externalBase
  ? `${new URL(externalBase).origin}${new URL(externalBase).pathname.replace(/\/?$/, '/')}`
  : 'http://127.0.0.1:52123/';

export default defineConfig({
  testDir: './e2e',
  testMatch: '**/*.spec.ts',
  fullyParallel: false,
  workers: 1,
  forbidOnly: Boolean(process.env.CI),
  reporter: 'list',
  use: {
    baseURL,
    browserName: 'chromium',
    trace: 'retain-on-failure',
    screenshot: 'only-on-failure',
  },
  webServer: externalBase ? undefined : {
    command: 'npm run dev -- --host 127.0.0.1 --port 52123 --strictPort --bypass-lock',
    url: new URL('book-1/explore', baseURL).href,
    reuseExistingServer: !process.env.CI,
    timeout: 120_000,
  },
});
