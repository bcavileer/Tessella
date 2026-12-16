import { defineConfig, devices } from '@playwright/test';

const externalBase = process.env.E2E_BASE_URL;
const baseURL = externalBase
  ? `${new URL(externalBase).origin}${new URL(externalBase).pathname.replace(/\/?$/, '/')}`
  : 'http://127.0.0.1:52123/';

const webGpuLaunchArgs = [
  '--enable-unsafe-webgpu',
  '--enable-unsafe-swiftshader',
  '--enable-features=Vulkan',
];

export default defineConfig({
  testDir: './e2e',
  forbidOnly: Boolean(process.env.CI),
  retries: process.env.CI ? 1 : 0,
  workers: 2,
  timeout: 45_000,
  expect: {
    timeout: 10_000,
  },
  reporter: process.env.CI
    ? [['list'], ['html', { open: 'never' }]]
    : 'list',
  use: {
    baseURL,
    actionTimeout: 15_000,
    navigationTimeout: 20_000,
    trace: process.env.CI ? 'on-first-retry' : 'retain-on-failure',
    screenshot: 'only-on-failure',
  },
  projects: [
    {
      name: 'ui',
      testDir: './e2e/specs',
      testMatch: '**/*.spec.ts',
      fullyParallel: true,
      use: { ...devices['Desktop Chrome'] },
    },
    {
      name: 'runtime',
      testDir: './e2e/runtime',
      testMatch: '**/*.spec.ts',
      fullyParallel: false,
      use: { ...devices['Desktop Chrome'] },
    },
    {
      name: 'gpu',
      testDir: './e2e/gpu',
      testMatch: '**/*.gpu.spec.ts',
      fullyParallel: false,
      timeout: 90_000,
      use: {
        ...devices['Desktop Chrome'],
        launchOptions: { args: webGpuLaunchArgs },
      },
    },
  ],
  webServer: externalBase
    ? undefined
    : {
        command: 'npm run dev -- --host 127.0.0.1 --port 52123 --strictPort --bypass-lock',
        url: new URL('instruments/tiling-workbench?book=periodic', baseURL).href,
        reuseExistingServer: !process.env.CI,
        timeout: 120_000,
      },
});
