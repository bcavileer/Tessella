import { defineConfig } from 'vitest/config';
import path from 'path';

export default defineConfig({
  resolve: {
    alias: {
      '@': path.resolve(import.meta.dirname, 'client', 'src'),
    },
  },
  test: {
    include: ['client/src/**/*.test.ts'],
    environment: 'node',
    setupFiles: ['./client/src/lib/native/lean-native-test-setup.ts'],
  },
});
