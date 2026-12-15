import { existsSync } from 'node:fs';
import path from 'node:path';
import { checkStamp } from '../../../../../scripts/artifact-fingerprint.mjs';

/**
 * Whether the Lean Wasm core is built. Throws when it is stale, or missing while
 * `TESSELLA_REQUIRE_NATIVE=1`; otherwise native tests skip when it is absent.
 */
export function nativeCoreBuilt(): boolean {
  if (!existsSync(path.join(process.cwd(), 'generated', 'lean-native', 'tessella-core.wasm'))) {
    if (process.env.TESSELLA_REQUIRE_NATIVE === '1') {
      throw new Error('generated/lean-native/tessella-core.wasm is missing; run npm run build:wasm.');
    }
    return false;
  }
  const problem = checkStamp('wasm');
  if (problem) throw new Error(problem);
  return true;
}
