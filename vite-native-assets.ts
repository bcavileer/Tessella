import { access } from 'node:fs/promises';
import path from 'node:path';
import type { Plugin } from 'vite';

const periodicNames = [
  'square', 'triangular', 'hexagonal', 'truncated-square', 'truncated-square-zero',
  'trihexagonal', 'elongated-triangular', 'snub-hexagonal', 'truncated-hexagonal',
  'snub-square', 'rhombitrihexagonal',
];

export function leanNativeAssetsPlugin(root: string): Plugin {
  const files = [
    { file: 'generated/lean-native/tessella-core.wasm', command: 'build:wasm' },
    ...['hexagonal', ...periodicNames.map((name) => `periodic-${name}`)].flatMap((name) =>
      ['wgsl', 'json'].map((extension) => ({
        file: `generated/lean-wgsl/${name}.${extension}`,
        command: 'build:wgsl',
      }))),
  ];
  return {
    name: 'tessella-lean-native-assets',
    async buildStart() {
      for (const { file, command } of files) {
        try {
          await access(path.join(root, file));
        } catch (error) {
          if ((error as NodeJS.ErrnoException).code === 'ENOENT') {
            throw new Error(`Missing ${file}. Run npm run ${command}.`, { cause: error });
          }
          throw error;
        }
      }
    },
  };
}
