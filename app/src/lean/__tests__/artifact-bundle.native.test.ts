import { copyFileSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { createServer, type Server } from 'node:http';
import type { AddressInfo } from 'node:net';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { pathToFileURL } from 'node:url';
import { afterEach, expect, it } from 'vitest';

type Fingerprint = typeof import('../../../../scripts/artifact-fingerprint.mjs');
type Bundle = typeof import('../../../../scripts/lean-artifact-bundle.mjs');

const cleanup: (() => void)[] = [];
afterEach(() => {
  for (const step of cleanup.splice(0)) step();
});

// The modules resolve the repository root from their own location, so copies in a
// scratch tree fetch into that tree.
async function scratchRepository() {
  const root = mkdtempSync(path.join(os.tmpdir(), 'tessella-bundle-'));
  cleanup.push(() => rmSync(root, { recursive: true, force: true }));
  const write = (file: string, text: string) => {
    mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
    writeFileSync(path.join(root, file), text);
  };
  const read = (file: string) => readFileSync(path.join(root, file), 'utf8');
  for (const file of [
    'proofs/Tessella/Exact/NumberLine.lean', 'proofs/Tools/EmitNumberLine.lean',
    'proofs/Tessella/Exact/Gilbreath.lean', 'proofs/Tools/EmitGilbreath.lean',
    'scripts/build-figure-data.mjs', 'proofs/lean-toolchain', 'proofs/lakefile.toml',
    'proofs/lake-manifest.json',
  ]) write(file, `-- ${file}\n`);
  for (const script of [
    'artifact-fingerprint.mjs',
    'lean-source-manifest.mjs',
    'lean-artifact-bundle.mjs',
    'ensure-lean-artifacts.mjs',
  ]) {
    copyFileSync(path.resolve('scripts', script), path.join(root, 'scripts', script));
  }
  const load = async <T>(script: string) => await import(pathToFileURL(path.join(root, 'scripts', script)).href) as T;
  const fingerprint = await load<Fingerprint>('artifact-fingerprint.mjs');
  const bundle = await load<Bundle>('lean-artifact-bundle.mjs');
  for (const file of fingerprint.requiredFigureFiles) write(`generated/figure-data/${file}`, `["${file}"]\n`);
  fingerprint.writeStamp('figures');
  return { root, fingerprint, bundle, write, read };
}

async function serve(files: Map<string, Buffer>) {
  const server: Server = createServer((request, response) => {
    const body = files.get(path.posix.basename(request.url ?? ''));
    response.writeHead(body ? 200 : 404).end(body);
  });
  await new Promise<void>((resolve) => server.listen(0, '127.0.0.1', resolve));
  cleanup.push(() => server.close());
  return `http://127.0.0.1:${(server.address() as AddressInfo).port}/releases`;
}

function removeFigures(root: string) {
  rmSync(path.join(root, 'generated/figure-data'), { recursive: true, force: true });
}

it('installs a published bundle whose inputs match', async () => {
  const { root, fingerprint, bundle, read } = await scratchRepository();
  const packed = bundle.packBundle('figures', path.join(root, 'out'));
  const baseUrl = await serve(new Map([[path.basename(packed), readFileSync(packed)]]));
  removeFigures(root);

  await expect(bundle.fetchBundle('figures', { baseUrl })).resolves.toEqual({ installed: true });
  expect(fingerprint.checkStamp('figures')).toBeNull();
  expect(read('generated/figure-data/parity.json')).toBe('["parity.json"]\n');
  expect(readdirSync(path.join(root, '.cache/lean-artifacts'))).toEqual([]);
});

it('reports a miss when no bundle is published for the local inputs', async () => {
  const { root, bundle, write, read } = await scratchRepository();
  const packed = bundle.packBundle('figures', path.join(root, 'out'));
  const baseUrl = await serve(new Map([[path.basename(packed), readFileSync(packed)]]));
  write('proofs/Tessella/Exact/NumberLine.lean', '-- edited\n');

  const result = await bundle.fetchBundle('figures', { baseUrl });
  expect(result).toMatchObject({ installed: false, reason: expect.stringMatching(/none is published/) });
  expect(read('generated/figure-data/parity.json')).toBe('["parity.json"]\n');
});

it('installs a matching file bundle, but rejects a mislabeled one', async () => {
  const { root, fingerprint, bundle, write } = await scratchRepository();
  const directory = path.join(root, 'bundle folder');
  const packed = bundle.packBundle('figures', directory);
  const baseUrl = pathToFileURL(directory).href;
  removeFigures(root);

  await expect(bundle.fetchBundle('figures', { baseUrl })).resolves.toEqual({ installed: true });
  expect(fingerprint.checkStamp('figures')).toBeNull();
  write('proofs/Tessella/Exact/NumberLine.lean', '-- edited\n');
  copyFileSync(packed, path.join(directory, bundle.bundleName('figures', fingerprint.inputsKey('figures'))));
  await expect(bundle.fetchBundle('figures', { baseUrl })).resolves.toMatchObject({
    installed: false, reason: expect.stringMatching(/does not match these sources.*NumberLine\.lean/),
  });
});

it('fetch-only ensure fails without trying to build missing artifacts', async () => {
  const { root } = await scratchRepository();
  removeFigures(root);

  const result = spawnSync(process.execPath, [path.join(root, 'scripts/ensure-lean-artifacts.mjs'), '--figures'], {
    encoding: 'utf8',
    env: {
      ...process.env,
      npm_execpath: '/unused-npm-cli',
      TESSELLA_ARTIFACT_FETCH_ONLY: '1',
      TESSELLA_ARTIFACT_URL: 'http://127.0.0.1:1/releases',
    },
  });
  expect(result.status).toBe(1);
  expect(result.stdout).toContain('No published figures bundle used');
  expect(result.stdout).not.toContain('Building figures artifacts');
});

it('rejects a bundle whose stamp does not match the local inputs', async () => {
  const { root, fingerprint, bundle, write, read } = await scratchRepository();
  const packed = bundle.packBundle('figures', path.join(root, 'out'));
  write('proofs/Tessella/Exact/NumberLine.lean', '-- edited\n');
  const wrongKey = bundle.bundleName('figures', fingerprint.inputsKey('figures'));
  const baseUrl = await serve(new Map([[wrongKey, readFileSync(packed)]]));

  const result = await bundle.fetchBundle('figures', { baseUrl });
  expect(result).toMatchObject({ installed: false, reason: expect.stringMatching(/does not match these sources.*NumberLine\.lean/) });
  expect(fingerprint.checkStamp('figures')).toMatch(/stale/);
  expect(read('generated/figure-data/parity.json')).toBe('["parity.json"]\n');
});

it('rejects a bundle containing a path outside the artifact', async () => {
  const { root, fingerprint, bundle, write } = await scratchRepository();
  write('scripts/evil.mjs', 'outside the artifact');
  const members = [
    ...fingerprint.requiredFigureFiles.map((file) => `generated/figure-data/${file}`),
    'generated/figure-data/figures.fingerprint', 'scripts/evil.mjs',
  ];
  const archive = path.join(root, 'evil.tar.gz');
  expect(spawnSync('tar', ['-czf', archive, ...members], { cwd: root }).status).toBe(0);
  rmSync(path.join(root, 'scripts/evil.mjs'));
  removeFigures(root);
  const name = bundle.bundleName('figures', fingerprint.inputsKey('figures'));
  const baseUrl = await serve(new Map([[name, readFileSync(archive)]]));

  const result = await bundle.fetchBundle('figures', { baseUrl });
  expect(result).toMatchObject({ installed: false, reason: expect.stringMatching(/unexpected path, scripts\/evil\.mjs/) });
  expect(existsSync(path.join(root, 'scripts/evil.mjs'))).toBe(false);
  expect(fingerprint.checkStamp('figures')).toMatch(/missing/);
});

it('prunes all but the newest bundles of each kind', async () => {
  const { bundle } = await scratchRepository();
  const key = (digit: string) => digit.repeat(64);
  const asset = (name: string, day: number) => ({ name, createdAt: `2026-12-0${day}T00:00:00Z` });
  const assets = [
    asset(`wasm-${key('a')}.tar.gz`, 1), asset(`wasm-${key('b')}.tar.gz`, 3), asset(`wasm-${key('c')}.tar.gz`, 2),
    asset(`source-${key('d')}.tar.gz`, 1), asset('notes.txt', 1),
  ];
  expect(bundle.assetsToPrune(assets, 2).map(({ name }) => name)).toEqual([`wasm-${key('a')}.tar.gz`]);
});

it('prunes stale packed bundles without removing the current bundle or unrelated files', async () => {
  const { root, fingerprint, bundle, write } = await scratchRepository();
  const directory = path.join(root, 'out');
  const stale = bundle.packBundle('figures', directory);
  write('proofs/Tessella/Exact/NumberLine.lean', '-- edited\n');
  fingerprint.writeStamp('figures');
  const current = bundle.packBundle('figures', directory);
  write('out/notes.txt', 'keep\n');

  bundle.prunePackedBundles(directory, new Set([path.basename(current)]));
  expect(existsSync(stale)).toBe(false);
  expect(readdirSync(directory).sort()).toEqual([path.basename(current), 'notes.txt'].sort());
});
