// Published bundles of the Lean-generated artifacts, so a clone without Lean can use them.
//
// CI packs each fresh artifact as `<kind>-<key>.tar.gz`, where the key is a hash of the
// artifact's input hashes (`inputsKey`), and uploads it to one rolling GitHub Release. A
// clone computes the same key from its own sources with Node alone and downloads the
// matching bundle. A bundle is installed only when every member is an expected output or
// the stamp, and the staged copy passes `checkStamp` against the local inputs.
import { spawnSync } from 'node:child_process';
import { randomUUID } from 'node:crypto';
import {
  copyFileSync,
  existsSync,
  lstatSync,
  mkdirSync,
  readdirSync,
  rmSync,
  writeFileSync,
} from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { artifacts, checkStamp, inputsKey } from './artifact-fingerprint.mjs';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

export const releaseTag = 'lean-artifacts';
export const defaultBaseUrl = `https://github.com/bcavileer/Tessella/releases/download/${releaseTag}`;
const bundlePattern = /^([a-z]+)-([a-f0-9]{64})\.tar\.gz$/;
const plainName = /^[A-Za-z0-9][A-Za-z0-9._-]*$/;

export const bundleName = (kind, key) => `${kind}-${key}.tar.gz`;

export function listBundles(directory) {
  return readdirSync(directory, { withFileTypes: true })
    .filter((entry) => {
      const match = bundlePattern.exec(entry.name);
      return entry.isFile() && match !== null && Object.hasOwn(artifacts, match[1]);
    })
    .map(({ name }) => name);
}

export function prunePackedBundles(directory, current) {
  for (const name of listBundles(directory)) {
    if (!current.has(name)) rmSync(path.join(directory, name));
  }
}

function tar(args, cwd) {
  const result = spawnSync('tar', args, { cwd, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 });
  if (result.error) throw result.error;
  if (result.status !== 0) throw new Error(`tar ${args[0]} failed: ${result.stderr.trim()}`);
  return result.stdout;
}

// Repository-relative paths a bundle of this kind may contain.
function isExpectedMember(kind, member) {
  const { outputDir, outputs, stamp } = artifacts[kind];
  if (member === stamp) return true;
  const prefix = `${outputDir}/`;
  if (!member.startsWith(prefix)) return false;
  const name = member.slice(prefix.length);
  return plainName.test(name) && name !== path.posix.basename(stamp) && outputs([name]).length === 1;
}

function memberPaths(kind, base) {
  const { outputDir, outputs, stamp } = artifacts[kind];
  const directory = path.join(base, outputDir);
  const names = existsSync(directory) ? outputs(readdirSync(directory).sort()) : [];
  return [...names.map((name) => `${outputDir}/${name}`), stamp];
}

/** Packs a fresh local artifact into `directory`; returns the bundle path. */
export function packBundle(kind, directory) {
  const issue = checkStamp(kind);
  if (issue) throw new Error(`Cannot publish stale ${kind} artifacts: ${issue}`);
  mkdirSync(directory, { recursive: true });
  const bundle = path.resolve(directory, bundleName(kind, inputsKey(kind)));
  tar(['-czf', bundle, '--', ...memberPaths(kind, root)], root);
  return bundle;
}

function listFiles(directory, prefix = '') {
  return readdirSync(directory, { withFileTypes: true }).flatMap((entry) => {
    const relative = `${prefix}${entry.name}`;
    if (entry.isDirectory()) return listFiles(path.join(directory, entry.name), `${relative}/`);
    return [relative];
  });
}

/** Why a staged bundle is unacceptable, or `null` when it may be installed. */
function checkStaged(kind, staging) {
  const members = tar(['-tzf', 'bundle.tar.gz'], staging).split('\n').filter(Boolean);
  const unexpected = members.find((member) => !isExpectedMember(kind, member));
  if (unexpected) return `it contains an unexpected path, ${unexpected}`;
  const extracted = path.join(staging, 'files');
  mkdirSync(extracted);
  tar(['-xzf', path.join('..', 'bundle.tar.gz')], extracted);
  for (const file of listFiles(extracted)) {
    if (!isExpectedMember(kind, file)) return `it unpacked an unexpected path, ${file}`;
    if (!lstatSync(path.join(extracted, file)).isFile()) return `${file} is not a regular file`;
  }
  const issue = checkStamp(kind, { outputRoot: extracted });
  return issue && `it does not match these sources: ${issue}`;
}

// Removes the old stamp first and writes the new one last, so an interrupted install
// leaves the artifact unstamped, and therefore rebuilt, rather than falsely fresh.
function install(kind, extracted) {
  const { outputDir, outputs, stamp } = artifacts[kind];
  rmSync(path.join(root, stamp), { force: true });
  const directory = path.join(root, outputDir);
  if (existsSync(directory)) {
    for (const name of outputs(readdirSync(directory))) rmSync(path.join(directory, name), { force: true });
  }
  mkdirSync(directory, { recursive: true });
  for (const member of memberPaths(kind, extracted)) {
    if (member === stamp) continue;
    copyFileSync(path.join(extracted, member), path.join(root, member));
  }
  mkdirSync(path.dirname(path.join(root, stamp)), { recursive: true });
  copyFileSync(path.join(extracted, stamp), path.join(root, stamp));
}

/**
 * Downloads and installs the published bundle matching the local inputs.
 * Resolves to `{ installed: true }`, or `{ installed: false, reason }` without touching
 * the local artifact when there is no usable bundle.
 */
export async function fetchBundle(kind, { baseUrl = defaultBaseUrl, timeoutMs = 120_000 } = {}) {
  let url;
  try {
    url = new URL(bundleName(kind, inputsKey(kind)), `${baseUrl.replace(/\/+$/, '')}/`);
  } catch (error) {
    return { installed: false, reason: `its key could not be computed: ${error.message}` };
  }
  const staging = path.join(root, '.cache', 'lean-artifacts', randomUUID());
  try {
    mkdirSync(staging, { recursive: true });
    const archive = path.join(staging, 'bundle.tar.gz');
    try {
      if (url.protocol === 'file:') {
        copyFileSync(fileURLToPath(url), archive);
      } else {
        const response = await fetch(url, { signal: AbortSignal.timeout(timeoutMs) });
        if (response.status === 404) return { installed: false, reason: `none is published for these sources (${url})` };
        if (!response.ok) return { installed: false, reason: `${url} returned HTTP ${response.status}` };
        writeFileSync(archive, Buffer.from(await response.arrayBuffer()));
      }
    } catch (error) {
      return { installed: false, reason: `${url} could not be read: ${error.message}` };
    }
    const issue = checkStaged(kind, staging);
    if (issue) return { installed: false, reason: `the bundle at ${url} was rejected: ${issue}` };
    install(kind, path.join(staging, 'files'));
    return { installed: true };
  } catch (error) {
    return { installed: false, reason: `the bundle at ${url} could not be unpacked: ${error.message}` };
  } finally {
    rmSync(staging, { recursive: true, force: true });
  }
}

/** Bundle assets to delete: all but the `keep` newest of each kind. Other assets are left alone. */
export function assetsToPrune(assets, keep) {
  const byKind = new Map();
  for (const asset of assets) {
    const match = bundlePattern.exec(asset.name);
    if (!match) continue;
    byKind.set(match[1], [...(byKind.get(match[1]) ?? []), asset]);
  }
  return [...byKind.values()].flatMap((group) => group
    .sort((a, b) => Date.parse(b.createdAt) - Date.parse(a.createdAt))
    .slice(keep));
}
