import { defineConfig } from 'vitest/config';
import path from 'path';

export default defineConfig({
  resolve: {
    alias: {
      '@': path.resolve(import.meta.dirname, 'client', 'src'),
    },
  },
  test: {
    include: [
      'client/src/lib/book/__tests__/book-1.test.ts',
      'client/src/lib/tilings/__tests__/build-indicator.test.ts',
      'client/src/lib/gpu/__tests__/geometry-transfer.test.ts',
      'client/src/lib/tilings/__tests__/grid-culling.test.ts',
      'client/src/lib/tilings/__tests__/permalink.test.ts',
      'client/src/lib/tilings/__tests__/performance-capture.test.ts',
      'client/src/lib/tilings/__tests__/randomize.test.ts',
      'client/src/lib/tilings/__tests__/tiling-proof-scope.test.ts',
    ],
    environment: 'node',
    setupFiles: ['./client/src/lib/native/lean-native-test-setup.ts'],
  },
});
