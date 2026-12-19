import { spawnSync } from 'node:child_process';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { artifacts, checkStamp, withArtifactDependencies } from './artifact-fingerprint.mjs';
import { defaultBaseUrl, fetchBundle } from './lean-artifact-bundle.mjs';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const npmCli = process.env.npm_execpath;
if (!npmCli) throw new Error('Run this script through `npm run ensure:lean-artifacts`.');

const args = new Set(process.argv.slice(2));
const supportedArgs = new Set(['--all', '--source', '--wasm', '--wgsl', '--figures', '--ledger']);
for (const arg of args) {
  if (!supportedArgs.has(arg)) throw new Error(`Unknown option ${arg}.`);
}
if (args.has('--all') && args.size > 1) {
  throw new Error('Use --all by itself, or select --wasm, --wgsl, --figures, --ledger, and/or --source.');
}

const selected = [];
if (args.has('--all')) {
  selected.push(...Object.keys(artifacts));
} else {
  if (args.has('--wasm')) selected.push('wasm');
  if (args.has('--wgsl')) selected.push('wgsl');
  if (args.has('--figures')) selected.push('figures');
  if (args.has('--ledger')) selected.push('ledger');
  if (args.has('--source')) selected.push('source');
  if (selected.length === 0) selected.push('wasm', 'wgsl', 'figures', 'ledger');
}

// Fetching first lets a clone without Lean use the bundles CI publishes from main.
// TESSELLA_ARTIFACT_FETCH=0 turns it off; TESSELLA_ARTIFACT_URL replaces the release URL.
const fetchEnabled = process.env.TESSELLA_ARTIFACT_FETCH !== '0';
const fetchOnly = process.env.TESSELLA_ARTIFACT_FETCH_ONLY === '1';
const baseUrl = process.env.TESSELLA_ARTIFACT_URL || defaultBaseUrl;

const kinds = withArtifactDependencies(selected);
let lakeChecked = false;
let staleCount = 0;
for (const kind of kinds) {
  const issue = checkStamp(kind);
  if (issue === null) continue;
  staleCount += 1;
  console.log(issue);
  let unpublished = 'fetching is turned off (TESSELLA_ARTIFACT_FETCH=0)';
  if (fetchEnabled) {
    const fetched = await fetchBundle(kind, { baseUrl });
    if (fetched.installed && checkStamp(kind) === null) {
      console.log(`Installed ${kind} artifacts from ${baseUrl}.`);
      continue;
    }
    unpublished = fetched.reason ?? 'the fetched bundle is not fresh';
  }
  console.log(`No published ${kind} bundle used: ${unpublished}.`);
  if (fetchOnly) {
    process.exitCode = 1;
    continue;
  }
  console.log(`Building ${kind} artifacts...`);
  if (!lakeChecked) {
    const lake = spawnSync('lake', ['--version'], { cwd: path.join(root, 'proofs'), stdio: 'ignore' });
    if (lake.error || lake.status !== 0) {
      throw new Error(
        `The ${kind} artifacts need rebuilding, no published bundle could be used, ` +
        'and Lake is unavailable. Either install Lean with ' +
        '`bash .devcontainer/setup-lean.sh`, or wait for CI on main to publish bundles for these sources; ' +
        'then run `npm run ensure:lean-artifacts` again.',
        { cause: lake.error },
      );
    }
    lakeChecked = true;
  }
  const result = spawnSync(process.execPath, [npmCli, 'run', artifacts[kind].command], {
    cwd: root,
    env: process.env,
    stdio: 'inherit',
  });
  if (result.error) throw result.error;
  if (result.status !== 0) process.exit(result.status ?? 1);
  const remainingIssue = checkStamp(kind);
  if (remainingIssue) throw new Error(`Artifact build did not produce fresh ${kind} files: ${remainingIssue}`);
}

if (staleCount === 0) {
  console.log(`Lean artifacts are current: ${kinds.join(', ')}.`);
}
