import wasmUrl from '../../../generated/lean-native/tessella-core.wasm?url';
import { instantiateNativeCore, setNativeCoreLoader } from './core';

export { wasmUrl };

setNativeCoreLoader(async () => {
  const response = await fetch(wasmUrl);
  if (!response.ok) throw new Error(`Unable to load the native core: HTTP ${response.status}`);
  return instantiateNativeCore(await response.arrayBuffer());
});
