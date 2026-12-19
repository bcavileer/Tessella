// Freshness fingerprints for the Lean-generated artifacts (gitignored, so nothing else
// ties them to the sources). A build records a content hash of every input file and of
// its outputs; a check recomputes both. Hashes rather than timestamps, because CI moves
// the artifacts between jobs.
//
// Builds call `snapshotInputs` before they start and `writeStamp` after they finish, so
// a source edited mid-build leaves the artifact stale rather than falsely fresh.
import { createHash, randomUUID } from 'node:crypto';
import {
  existsSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  renameSync,
  rmSync,
  statSync,
  writeFileSync,
} from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { deriveLeanSourceManifest } from './lean-source-manifest.mjs';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

const shared = ['proofs/lean-toolchain', 'proofs/lakefile.toml', 'proofs/lake-manifest.json'];
const binaryenLockEntry = 'node_modules/binaryen';

const periodicNames = [
  'square', 'triangular', 'hexagonal', 'truncated-square', 'truncated-square-zero',
  'trihexagonal', 'elongated-triangular', 'snub-hexagonal', 'truncated-hexagonal',
  'snub-square', 'rhombitrihexagonal', 'truncated-trihexagonal',
];
export const requiredWgslFiles = ['hexagonal', ...periodicNames.map((name) => `periodic-${name}`)]
  .flatMap((name) => [`${name}.wgsl`, `${name}.json`]);
export const requiredFigureFiles = [
  'common-step.json',
  'midpoint.json',
  'diagonal-rearrangement.json',
  'near-misses.json',
  'parity.json',
  'gilbreath-triangle.json',
  'gilbreath-meteor.json',
  'gilbreath-depth.json',
];
export const requiredLedgerFiles = ['headline-theorems.json'];

// Directories contribute their `.lean` files, recursively.
// Stamps use the `.fingerprint` extension so the `*.wgsl` and `*.json` globs in
// app/src/tilings/draw/gpu/periodic/assets.ts never bundle them.
export const artifacts = {
  wasm: {
    command: 'build:wasm',
    inputs: [
      'proofs/Tessella/Exact', 'proofs/Tessella/Native',
      'native/bridge.c', 'native/shims.cpp',
      'scripts/build-lean-wasm.mjs', 'scripts/native-common.mjs', ...shared,
    ],
    outputDir: 'generated/lean-native',
    outputs: (names) => names.filter((name) => name === 'tessella-core.wasm'),
    stamp: 'generated/lean-native/tessella-core.fingerprint',
  },
  wgsl: {
    command: 'build:wgsl',
    inputs: [
      'proofs/Tessella/Exact', 'proofs/Tessella/Native',
      'proofs/Tools/EmitWgsl.lean', 'scripts/build-lean-wgsl.mjs', ...shared,
    ],
    outputDir: 'generated/lean-wgsl',
    outputs: (names) => names.filter((name) => /\.(wgsl|json)$/.test(name)),
    stamp: 'generated/lean-wgsl/lean-wgsl.fingerprint',
  },
  figures: {
    command: 'build:figures',
    inputs: [
      'proofs/Tessella/Exact/NumberLine.lean',
      'proofs/Tools/EmitNumberLine.lean',
      'proofs/Tessella/Exact/Gilbreath.lean',
      'proofs/Tools/EmitGilbreath.lean',
      'scripts/build-figure-data.mjs', ...shared,
    ],
    outputDir: 'generated/figure-data',
    outputs: (names) => names.filter((name) => requiredFigureFiles.includes(name)),
    stamp: 'generated/figure-data/figures.fingerprint',
  },
  ledger: {
    command: 'build:ledger',
    inputs: [
      'proofs/Tessella/Proofs/Ledger.lean',
      'proofs/Tools/EmitHeadlineTheorems.lean',
      'scripts/build-lean-ledger.mjs', ...shared,
    ],
    outputDir: 'generated/lean-ledger',
    outputs: (names) => names.filter((name) => requiredLedgerFiles.includes(name)),
    stamp: 'generated/lean-ledger/ledger.fingerprint',
  },
  source: {
    command: 'build:lean-source',
    dependencies: ['ledger'],
    inputs: [
      'proofs/Tessella',
      'proofs/Tools/ExportSource.lean',
      'scripts/build-lean-source.mjs',
      'scripts/lean-source-manifest.mjs', ...shared,
    ],
    outputDir: 'app/public/lean-source',
    outputs: (names) => names.filter((name) => name.endsWith('.json')),
    stamp: 'generated/lean-source.fingerprint',
  },
};

function spec(kind) {
  const found = artifacts[kind];
  if (!found) throw new Error(`Unknown artifact kind ${kind}; expected ${Object.keys(artifacts).join(' or ')}.`);
  return found;
}

export function withArtifactDependencies(kinds) {
  const included = new Set();
  const include = (kind) => {
    if (included.has(kind)) return;
    included.add(kind);
    for (const dependency of spec(kind).dependencies ?? []) include(dependency);
  };
  kinds.forEach(include);
  return Object.keys(artifacts).filter((kind) => included.has(kind));
}

const sha256 = (content) => createHash('sha256').update(content).digest('hex');
const hashFile = (file) => sha256(readFileSync(file));

function leanFiles(directory) {
  return readdirSync(directory, { withFileTypes: true }).flatMap((entry) => {
    const child = path.join(directory, entry.name);
    if (entry.isDirectory()) return leanFiles(child);
    return entry.isFile() && entry.name.endsWith('.lean') ? [child] : [];
  });
}

/** Content hash of every input file, keyed by repository-relative POSIX path. */
export function snapshotInputs(kind) {
  const files = spec(kind).inputs.flatMap((input) => {
    const absolute = path.join(root, input);
    if (!statSync(absolute).isDirectory()) return [absolute];
    return leanFiles(absolute);
  });
  const relative = (file) => path.relative(root, file).split(path.sep).join('/');
  const entries = files.map((file) => [relative(file), hashFile(file)]);
  if (kind === 'source') {
    const { moduleManifest } = deriveLeanSourceManifest(root);
    entries.push(['published Lean module list', sha256(JSON.stringify(moduleManifest))]);
  }
  if (kind === 'wasm') {
    const lock = JSON.parse(readFileSync(path.join(root, 'package-lock.json'), 'utf8'));
    const { version, integrity } = lock.packages?.[binaryenLockEntry] ?? {};
    if (typeof version !== 'string' || typeof integrity !== 'string') {
      throw new Error(`Missing Binaryen version or integrity for ${binaryenLockEntry} in package-lock.json.`);
    }
    entries.push([`package-lock.json (${binaryenLockEntry})`, sha256(JSON.stringify([version, integrity]))]);
  }
  return Object.fromEntries(entries.sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0)));
}

export function inputsKey(kind) {
  return sha256(JSON.stringify(snapshotInputs(kind)));
}

function snapshotOutputs(kind, outputRoot = root) {
  const { outputDir, outputs } = spec(kind);
  const directory = path.join(outputRoot, outputDir);
  if (!existsSync(directory)) return {};
  return Object.fromEntries(outputs(readdirSync(directory).sort())
    .map((name) => [name, hashFile(path.join(directory, name))]));
}

export function writeStamp(kind, inputs = snapshotInputs(kind)) {
  const outputs = snapshotOutputs(kind);
  if (Object.keys(outputs).length === 0) throw new Error(`No ${kind} outputs to fingerprint.`);
  const stamp = path.join(root, spec(kind).stamp);
  mkdirSync(path.dirname(stamp), { recursive: true });
  const temporary = `${stamp}.${randomUUID()}.tmp`;
  try {
    writeFileSync(temporary, `${JSON.stringify({ kind, inputs, outputs }, null, 2)}\n`, { flag: 'wx' });
    renameSync(temporary, stamp);
  } finally {
    rmSync(temporary, { force: true });
  }
}

function isHashMap(value) {
  return value !== null && typeof value === 'object' && !Array.isArray(value) &&
    Object.values(value).every((hash) => typeof hash === 'string' && /^[a-f0-9]{64}$/.test(hash));
}

function describeChanges(expected, actual) {
  const names = [...new Set([...Object.keys(expected), ...Object.keys(actual)])].sort();
  const changed = names.filter((name) => expected[name] !== actual[name]);
  const shown = changed.slice(0, 5).join(', ');
  return changed.length > 5 ? `${shown} and ${changed.length - 5} more` : shown;
}

/**
 * `null` when the artifact is present and fresh, otherwise why it is not.
 * `outputRoot` checks outputs and stamp staged elsewhere against this repository's inputs.
 */
export function checkStamp(kind, { outputRoot = root } = {}) {
  const { command, outputDir, stamp } = spec(kind);
  const rebuild = `Run npm run ${command}.`;
  if (kind === 'source') {
    const dependencyIssue = checkStamp('ledger');
    if (dependencyIssue) return `Lean source artifacts require a current headline ledger. ${dependencyIssue}`;
  }
  const outputs = snapshotOutputs(kind, outputRoot);
  if (Object.keys(outputs).length === 0) return `The Lean ${kind} artifacts in ${outputDir} are missing. ${rebuild}`;
  let recorded;
  try {
    recorded = JSON.parse(readFileSync(path.join(outputRoot, stamp), 'utf8'));
  } catch (error) {
    if (error.code === 'ENOENT') return `The Lean ${kind} artifacts have no fingerprint (${stamp}). ${rebuild}`;
    return `The Lean ${kind} fingerprint is unreadable or malformed (${stamp}): ${error.message}. ${rebuild}`;
  }
  if (recorded?.kind !== kind || !isHashMap(recorded.inputs) || !isHashMap(recorded.outputs)) {
    return `The Lean ${kind} fingerprint is malformed (${stamp}). ${rebuild}`;
  }
  const inputs = describeChanges(recorded.inputs, snapshotInputs(kind));
  if (inputs) return `The Lean ${kind} artifacts are stale; inputs changed since they were built: ${inputs}. ${rebuild}`;
  const changedOutputs = describeChanges(recorded.outputs, outputs);
  if (changedOutputs) {
    return `The Lean ${kind} artifacts in ${outputDir} differ from the build that fingerprinted them: ${changedOutputs}. ${rebuild}`;
  }
  return null;
}
