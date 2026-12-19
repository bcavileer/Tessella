import type { Plugin } from 'vite';
import { deriveLeanSourceManifest } from './scripts/lean-source-manifest.mjs';

const VIRTUAL_ID = 'virtual:tessella-proof-data';
const RESOLVED_VIRTUAL_ID = `\0${VIRTUAL_ID}`;

export function proofDataPlugin(root: string, generatedDir: string): Plugin {
  return {
    name: 'tessella-proof-data',
    resolveId(source) {
      return source === VIRTUAL_ID ? RESOLVED_VIRTUAL_ID : undefined;
    },
    load(id) {
      if (id !== RESOLVED_VIRTUAL_ID) return undefined;
      const { headlineTheorems, moduleManifest, inputFiles } = deriveLeanSourceManifest(root, generatedDir);
      for (const file of inputFiles) this.addWatchFile(file);
      return [
        `export const HEADLINE_THEOREMS_DATA = ${JSON.stringify({ schemaVersion: 1, theorems: headlineTheorems })};`,
        `export const LEAN_SOURCE_MODULES_DATA = ${JSON.stringify(moduleManifest)};`,
      ].join('\n');
    },
  };
}
