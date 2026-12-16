import { defineConfig } from 'vitest/config';
import react from '@vitejs/plugin-react';
import path from 'path';

const alias = {
  '@': path.resolve(import.meta.dirname, 'app', 'src'),
};

export default defineConfig({
  test: {
    projects: [
      {
        plugins: [react()],
        resolve: { alias },
        test: {
          name: 'unit',
          include: ['app/src/**/*.test.ts'],
          exclude: ['app/src/**/*.native.test.ts'],
          environment: 'node',
        },
      },
      {
        plugins: [react()],
        resolve: { alias },
        test: {
          name: 'component',
          include: ['app/src/**/*.test.tsx'],
          environment: 'happy-dom',
          setupFiles: ['./app/src/test/component-setup.ts'],
        },
      },
      {
        plugins: [react()],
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
