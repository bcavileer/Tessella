import { defineConfig } from 'vitest/config';
import react from '@vitejs/plugin-react';
import { katexProsePlugin } from './vite-katex-prose.ts';
import { proofDataPlugin } from './vite-proof-data.ts';

import { alias, generatedDir } from './vite-paths.ts';

const plugins = () => [react(), katexProsePlugin(import.meta.dirname), proofDataPlugin(import.meta.dirname, generatedDir)];

export default defineConfig({
  test: {
    globalSetup: ['./app/src/lean/artifact-global-setup.ts'],
    projects: [
      {
        plugins: plugins(),
        resolve: { alias },
        test: {
          name: 'unit',
          include: ['app/src/**/*.test.ts'],
          exclude: ['app/src/**/*.native.test.ts'],
          environment: 'node',
        },
      },
      {
        plugins: plugins(),
        resolve: { alias },
        test: {
          name: 'component',
          include: ['app/src/**/*.test.tsx'],
          environment: 'happy-dom',
          setupFiles: ['./app/src/test/component-setup.ts'],
        },
      },
      {
        plugins: plugins(),
        resolve: { alias },
        test: {
          name: 'native',
          include: ['app/src/**/*.native.test.ts'],
          environment: 'node',
          setupFiles: ['./app/src/lean/test-setup.ts'],
        },
      },
    ],
  },
});
