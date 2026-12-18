import { defineConfig } from 'vitest/config';
import react from '@vitejs/plugin-react';
import path from 'path';
import { katexProsePlugin } from './vite-katex-prose.ts';
import { proofDataPlugin } from './vite-proof-data.ts';

const alias = {
  '@': path.resolve(import.meta.dirname, 'app', 'src'),
};
const plugins = () => [react(), katexProsePlugin(import.meta.dirname), proofDataPlugin(import.meta.dirname)];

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
