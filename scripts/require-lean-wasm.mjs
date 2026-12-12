import { access } from 'node:fs/promises';
import path from 'node:path';

const wasm = path.resolve('generated/lean-native/tessella-core.wasm');
try {
  await access(wasm);
} catch (error) {
  if (error?.code === 'ENOENT') {
    throw new Error('The Lean WebAssembly core is missing. Run npm run build:wasm.', { cause: error });
  }
  throw error;
}
