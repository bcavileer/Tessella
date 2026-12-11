import { readFile } from 'node:fs/promises';
import path from 'node:path';
import { instantiateNativeCore, setNativeCoreLoader } from './lean-native';

/** Loads the core from `generated/lean-native` (build it with `npm run build:wasm`). */
export function useNativeNodeHost(): void {
  setNativeCoreLoader(async () => instantiateNativeCore(
    await readFile(path.join(process.cwd(), 'generated', 'lean-native', 'tessella-core.wasm')),
  ));
}
