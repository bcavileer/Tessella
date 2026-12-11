#!/usr/bin/env node
import { execFile } from 'node:child_process';
import { createHash } from 'node:crypto';
import { copyFile, cp, mkdir, mkdtemp, readFile, readdir, rename, rm, stat, writeFile } from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';

const exec = promisify(execFile);
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const proofs = path.join(root, 'proofs');
const proofsWasm = path.join(root, 'proofs-wasm');
const output = path.join(root, 'generated', 'lean-vir');
const statePath = path.join(output, '.source-hash');
const inputs = [
  [proofs, 'lean-toolchain'],
  [proofs, 'lakefile.lean'],
  [proofs, 'lake-manifest.json'],
  [proofs, 'TessellaExact.lean'],
  [proofs, 'TessellaProofs.lean'],
  [proofs, 'TessellaExact'],
  [proofs, 'TessellaProofs/Q3Real.lean'],
  [proofsWasm, 'lean-toolchain'],
  [proofsWasm, 'lakefile.lean'],
  [proofsWasm, 'lake-manifest.json'],
  [proofsWasm, 'TessellaWasm'],
];

async function visit(file) {
  const info = await stat(file);
  if (!info.isDirectory()) return [file];
  const entries = await readdir(file);
  const children = await Promise.all(entries.sort().map((entry) => visit(path.join(file, entry))));
  return children.flat();
}

async function sourceHash() {
  const hash = createHash('sha256');
  const files = (await Promise.all(inputs.map(([base, item]) => visit(path.join(base, item)))))
    .flat().sort();
  for (const file of files) {
    hash.update(path.relative(root, file));
    hash.update('\0');
    hash.update(await readFile(file));
    hash.update('\0');
  }
  hash.update(path.relative(root, fileURLToPath(import.meta.url)));
  hash.update('\0');
  hash.update(await readFile(fileURLToPath(import.meta.url)));
  return hash.digest('hex');
}

async function commandVersion(command, args) {
  try {
    const result = await exec(command, args, { cwd: root });
    return `${result.stdout}${result.stderr}`.trim();
  } catch (error) {
    if (error && typeof error === 'object' && 'code' in error && error.code === 'ENOENT') {
      throw new Error(
        `${command} is unavailable. Install the Lean toolchain with the Codespaces/devcontainer setup or see proofs/README.md.`,
      );
    }
    throw error;
  }
}

async function checkToolchain() {
  await commandVersion('lean', ['--version']);
  await commandVersion('lake', ['--version']);
  const requested = (await readFile(path.join(proofs, 'lean-toolchain'), 'utf8')).trim();
  const selected = await commandVersion('lean', ['--print-prefix']);
  if (!selected.includes(requested.replace('leanprover/lean4:', ''))) {
    console.warn(`Lean toolchain path does not visibly match ${requested}; continuing with Lake's project-local selection.`);
  }
}

async function validExisting(hash) {
  try {
    const [saved, configText, workerSource] = await Promise.all([
      readFile(statePath, 'utf8'),
      readFile(path.join(output, 'app.json'), 'utf8'),
      readFile(path.join(root, 'generated', 'lean-vir-worker.ts'), 'utf8'),
    ]);
    if (!workerSource || saved.trim() !== hash) return false;
    const config = JSON.parse(configText);
    for (const manifest of [config.runtimeManifest, config.programManifest]) {
      const manifestPath = path.join(output, manifest.replaceAll('/', path.sep));
      const bundle = JSON.parse(await readFile(manifestPath, 'utf8'));
      for (const file of bundle.descriptor.files ?? []) {
        const filePath = path.join(path.dirname(manifestPath), file.path.replaceAll('/', path.sep));
        const bytes = await readFile(filePath);
        if (
          bytes.byteLength !== file.byteLength ||
          createHash('sha256').update(bytes).digest('hex') !== file.sha256
        ) return false;
      }
      for (const file of bundle.descriptor.fileEntries ?? []) {
        await readFile(path.join(path.dirname(manifestPath), file.path.replaceAll('/', path.sep)));
      }
    }
    return true;
  } catch {
    return false;
  }
}

async function publishWorkerRuntime() {
  const config = JSON.parse(await readFile(path.join(output, 'app.json'), 'utf8'));
  const runtimeManifest = path.join(output, config.runtimeManifest.replaceAll('/', path.sep));
  const runtimeDirectory = path.dirname(runtimeManifest);
  const programManifest = path.join(output, config.programManifest.replaceAll('/', path.sep));
  const programDirectory = path.dirname(programManifest);
  const packageSet = JSON.parse(
    await readFile(path.join(programDirectory, 'program.irpkg-set.json'), 'utf8'),
  );
  const generated = path.join(root, 'generated');
  const workerDirectory = path.join(generated, 'lean-vir-worker');
  await mkdir(workerDirectory, { recursive: true });
  await copyFile(path.join(runtimeDirectory, 'runtime.wasm'), path.join(workerDirectory, 'runtime.wasm'));
  await cp(
    path.join(proofsWasm, '.lake', 'packages', 'lean_vir', 'web', 'src'),
    path.join(workerDirectory, 'sdk'),
    { recursive: true },
  );
  const packages = [];
  for (const entry of packageSet.packages) {
    packages.push((await readFile(path.join(programDirectory, entry.path))).toString('base64'));
  }
  const source = `import runtimeModule from './lean-vir-worker/runtime.wasm';\n` +
    `// @ts-expect-error Generated Lean VIR JavaScript runtime has no declaration file.\n` +
    `import { createVirRuntime } from './lean-vir-worker/sdk/vir-runtime.js';\n` +
    `const encoded = ${JSON.stringify(packages)};\n` +
    `function decode(value: string): Uint8Array {\n` +
    `  const binary = atob(value);\n` +
    `  return Uint8Array.from(binary, (character) => character.charCodeAt(0));\n` +
    `}\n` +
    `export function createLeanVirRuntime() {\n` +
    `  return createVirRuntime({ wasmModule: runtimeModule, irPackageSet: encoded.map(decode) });\n` +
    `}\n`;
  await writeFile(path.join(generated, 'lean-vir-worker.ts'), source);
}

async function publish(hash) {
  await checkToolchain();
  await import('node:fs/promises').then(({ mkdir }) =>
    mkdir(path.join(root, 'generated'), { recursive: true }));
  const temporary = await mkdtemp(path.join(root, 'generated', '.lean-vir-'));
  try {
    await exec('lake', ['exe', 'publish_tessella_wasm', temporary], { cwd: proofsWasm });
    await writeFile(path.join(temporary, '.source-hash'), `${hash}\n`);
    await rm(output, { recursive: true, force: true });
    await rename(temporary, output);
    await publishWorkerRuntime();
    console.log(`Published Lean VIR assets to ${path.relative(root, output)}`);
  } catch (error) {
    await rm(temporary, { recursive: true, force: true });
    throw error;
  }
}

const hash = await sourceHash();
if (await validExisting(hash)) {
  console.log(`Lean VIR assets are current (${hash.slice(0, 12)}).`);
} else {
  try {
    await publish(hash);
  } catch (error) {
    if (process.env.TESSELLA_REQUIRE_LEAN === '1') throw error;
    console.warn(`Lean VIR assets unavailable; continuing without the optional backend: ${error.message}`);
  }
}
