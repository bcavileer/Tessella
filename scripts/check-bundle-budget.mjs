import { gzipSync } from 'node:zlib';
import { readFileSync, statSync } from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';

const numberLineFigures = [
  'common-step',
  'midpoint',
  'diagonal-rearrangement',
  'near-misses',
  'parity',
].map((name) => ({
  name,
  source: `src/content/number-theory/numbers-on-the-line/instruments/${name}/instrument.tsx`,
}));

export function collectStaticJavaScriptFiles(manifest, entryKey) {
  const files = new Set();
  const visited = new Set();
  const visit = (key) => {
    if (visited.has(key)) return;
    const entry = manifest[key];
    if (!entry || typeof entry !== 'object') {
      throw new Error(`Build manifest references missing entry "${key}".`);
    }
    visited.add(key);
    if (typeof entry.file === 'string' && entry.file.endsWith('.js')) files.add(entry.file);
    if (entry.imports !== undefined && !Array.isArray(entry.imports)) {
      throw new Error(`Build manifest entry "${key}" has malformed imports.`);
    }
    for (const dependency of entry.imports ?? []) visit(dependency);
  };
  visit(entryKey);
  if (files.size === 0) {
    throw new Error(`Build manifest entry "${entryKey}" resolves to no JavaScript files.`);
  }
  return files;
}

function findNumberLineEntry(manifest, { name, source }) {
  const matches = Object.entries(manifest).filter(([key, entry]) => {
    const modulePath = String(entry.src ?? key).replaceAll('\\', '/');
    return modulePath.endsWith(source);
  });
  if (matches.length !== 1) {
    throw new Error(`Expected one build-manifest entry for the ${name} figure; found ${matches.length}.`);
  }
  const [key, entry] = matches[0];
  if (entry.isDynamicEntry !== true || typeof entry.file !== 'string' || !entry.file.endsWith('.js')) {
    throw new Error(`The ${name} figure is not emitted as a lazy JavaScript entry.`);
  }
  return [key, entry];
}

export function numberLineFigureBundles(manifest, initialFiles) {
  const ownedEntries = new Map();
  return numberLineFigures.map((figure) => {
    const [key, entry] = findNumberLineEntry(manifest, figure);
    if (initialFiles.has(entry.file)) {
      throw new Error(`The ${figure.name} figure entry is part of the initial JavaScript.`);
    }
    const owner = ownedEntries.get(entry.file);
    if (owner) {
      throw new Error(`The ${owner} and ${figure.name} figures share one lazy entry chunk.`);
    }
    ownedEntries.set(entry.file, figure.name);
    const files = [...collectStaticJavaScriptFiles(manifest, key)]
      .filter((file) => !initialFiles.has(file));
    if (files.length === 0) {
      throw new Error(`The ${figure.name} figure has no lazy JavaScript dependencies.`);
    }
    return { name: figure.name, files };
  });
}

function assetPath(file, outputDirectory) {
  const resolved = path.resolve(outputDirectory, file);
  if (!resolved.startsWith(`${outputDirectory}${path.sep}`)) {
    throw new Error(`Build manifest contains an asset outside the output directory: "${file}".`);
  }
  if (!statSync(resolved, { throwIfNoEntry: false })?.isFile()) {
    throw new Error(`Missing JavaScript asset from build manifest: ${resolved}`);
  }
  return resolved;
}

function gzipSize(files, outputDirectory) {
  return files.reduce((total, file) =>
    total + gzipSync(readFileSync(assetPath(file, outputDirectory)), { level: 9 }).byteLength, 0);
}

function checkBundleBudget() {
  const outputDirectory = path.resolve(import.meta.dirname, '../dist/public');
  const manifest = JSON.parse(readFileSync(path.join(outputDirectory, '.vite/manifest.json'), 'utf8'));
  const initialFiles = collectStaticJavaScriptFiles(manifest, 'index.html');
  const budget = 180 * 1024;
  const figureBudget = 16 * 1024;
  const totalGzip = gzipSize([...initialFiles], outputDirectory);
  console.log(`Initial JavaScript: ${totalGzip.toLocaleString()} / ${budget.toLocaleString()} gzip bytes.`);
  if (totalGzip > budget) {
    throw new Error('Initial JavaScript exceeds the 180 KiB gzip budget.');
  }

  for (const figure of numberLineFigureBundles(manifest, initialFiles)) {
    const gzip = gzipSize(figure.files, outputDirectory);
    console.log(`${figure.name}: ${gzip.toLocaleString()} / ${figureBudget.toLocaleString()} gzip bytes.`);
    if (gzip > figureBudget) {
      throw new Error(`The ${figure.name} figure exceeds its 16 KiB gzip budget.`);
    }
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) {
  checkBundleBudget();
}
