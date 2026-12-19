import { access } from 'node:fs/promises';
import path from 'node:path';
import type { Plugin } from 'vite';
import { requiredFigureFiles, requiredLedgerFiles, requiredWgslFiles } from './scripts/artifact-fingerprint.mjs';

export function leanNativeAssetsPlugin(generatedDir: string): Plugin {
  const files = [
    { file: 'lean-native/tessella-core.wasm', command: 'build:wasm' },
    ...requiredWgslFiles.map((name) => ({
      file: `lean-wgsl/${name}`,
      command: 'build:wgsl',
    })),
    ...requiredFigureFiles.map((name) => ({
      file: `figure-data/${name}`,
      command: 'build:figures',
    })),
    ...requiredLedgerFiles.map((name) => ({
      file: `lean-ledger/${name}`,
      command: 'build:ledger',
    })),
  ];
  return {
    name: 'tessella-lean-native-assets',
    async buildStart() {
      for (const { file, command } of files) {
        try {
          await access(path.join(generatedDir, file));
        } catch (error) {
          if ((error as NodeJS.ErrnoException).code === 'ENOENT') {
            throw new Error(`Missing ${path.join(generatedDir, file)}. Run npm run ${command}.`, { cause: error });
          }
          throw error;
        }
      }
    },
  };
}
