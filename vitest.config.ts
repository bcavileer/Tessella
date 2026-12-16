import { defineConfig } from 'vitest/config';
import react from '@vitejs/plugin-react';
import path from 'path';

const alias = {
  '@': path.resolve(import.meta.dirname, 'client', 'src'),
};

export default defineConfig({
  test: {
    projects: [
      {
        resolve: { alias },
        test: {
          name: 'unit',
          include: ['client/src/**/*.test.ts'],
          exclude: ['client/src/**/*.native.test.ts'],
          environment: 'node',
        },
      },
      {
        plugins: [react()],
        resolve: { alias },
        test: {
          name: 'component',
          include: ['client/src/**/*.test.tsx'],
          environment: 'happy-dom',
          setupFiles: ['./client/src/test/component-setup.ts'],
        },
      },
      {
        resolve: { alias },
        test: {
          name: 'native',
          include: ['client/src/**/*.native.test.ts'],
          environment: 'node',
          setupFiles: ['./client/src/lib/native/lean-native-test-setup.ts'],
        },
      },
    ],
  },
});
