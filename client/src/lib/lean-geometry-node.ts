import { readFile } from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { setLeanGeometryHostLoader, VirProgram } from './lean-geometry';

interface NodeVirModule {
  createVirRuntime(options: {
    wasmUrl: URL;
    irPackageSet: URL;
    fetchBytes(url: URL | string): Promise<Uint8Array>;
  }): Promise<{
    call(name: string, ...args: number[]): unknown;
    dispose(): void;
  }>;
}

const root = process.cwd();
const generated = path.join(root, 'generated', 'lean-vir');

async function fileBytes(url: URL | string): Promise<Uint8Array> {
  const target = typeof url === 'string' ? new URL(url) : url;
  return new Uint8Array(await readFile(fileURLToPath(target)));
}

async function loadNodeProgram(): Promise<VirProgram> {
  const runtimePath = path.join(
    root,
    'proofs',
    '.lake',
    'packages',
    'lean_vir',
    'web',
    'src',
    'vir-runtime-node.js',
  );
  const module = await import(/* @vite-ignore */ pathToFileURL(runtimePath).href) as NodeVirModule;
  const config = JSON.parse(await readFile(path.join(generated, 'app.json'), 'utf8')) as {
    runtimeManifest: string;
    programManifest: string;
  };
  const base = pathToFileURL(`${generated}${path.sep}`);
  const runtimeDirectory = new URL(config.runtimeManifest.replace(/bundle\.json$/, ''), base);
  const programDirectory = new URL(config.programManifest.replace(/bundle\.json$/, ''), base);
  return module.createVirRuntime({
    wasmUrl: new URL('runtime.wasm', runtimeDirectory),
    irPackageSet: new URL('program.irpkg-set.json', programDirectory),
    fetchBytes: fileBytes,
  });
}

export function useLeanNodeHost(): void {
  setLeanGeometryHostLoader(loadNodeProgram);
}
