import { gzipSync } from 'node:zlib';
import { readdirSync, readFileSync, statSync } from 'node:fs';
import path from 'node:path';

const outputDirectory = path.resolve(import.meta.dirname, '../dist/public');
const budget = 180 * 1024;
const numberLineBudget = 16 * 1024;
const html = readFileSync(path.join(outputDirectory, 'index.html'), 'utf8');

function attribute(tag, name) {
  return new RegExp(`\\b${name}=["']([^"']+)["']`).exec(tag)?.[1];
}

function assetFile(reference) {
  const pathname = new URL(reference, 'https://tessella.invalid').pathname;
  const marker = pathname.lastIndexOf('/assets/');
  if (marker < 0) throw new Error(`Unexpected built asset path "${reference}".`);
  return path.join(outputDirectory, pathname.slice(marker + 1));
}

const entryFiles = [...html.matchAll(/<(?:script|link)\b[^>]*>/g)]
  .map(([tag]) => {
    const isEntry = tag.startsWith('<script')
      ? attribute(tag, 'type') === 'module'
      : attribute(tag, 'rel') === 'modulepreload';
    const reference = attribute(tag, tag.startsWith('<script') ? 'src' : 'href');
    return isEntry && reference?.endsWith('.js') ? assetFile(reference) : undefined;
  })
  .filter((filename) => filename !== undefined);
if (entryFiles.length === 0) throw new Error('No initial JavaScript entry was found in dist/public/index.html.');

const initialFiles = new Set();
const visit = (filename) => {
  if (initialFiles.has(filename)) return;
  if (!statSync(filename).isFile()) throw new Error(`Missing initial JavaScript asset: ${filename}`);
  initialFiles.add(filename);
  const code = readFileSync(filename, 'utf8');
  for (const [, reference] of code.matchAll(/(?:\bfrom\s*|\bimport\s*)["']([^"']+\.js(?:\?[^"']*)?)["']/g)) {
    visit(path.resolve(path.dirname(filename), reference));
  }
};
for (const filename of entryFiles) visit(filename);

const totalGzip = [...initialFiles].reduce((total, filename) =>
  total + gzipSync(readFileSync(filename), { level: 9 }).byteLength, 0);
console.log(`Initial JavaScript: ${totalGzip.toLocaleString()} / ${budget.toLocaleString()} gzip bytes.`);
if (totalGzip > budget) {
  throw new Error('Initial JavaScript exceeds the 180 KiB gzip budget.');
}

const numberLineChunks = readdirSync(path.join(outputDirectory, 'assets'))
  .filter((filename) => /^number-line-[\w-]+\.js$/.test(filename));
if (numberLineChunks.length === 0) {
  throw new Error('Expected lazy Numbers on the Line figure chunks; found none.');
}
for (const filename of numberLineChunks) {
  const file = path.join(outputDirectory, 'assets', filename);
  if (initialFiles.has(file)) throw new Error(`${filename} is part of the initial JavaScript.`);
  const gzip = gzipSync(readFileSync(file), { level: 9 }).byteLength;
  console.log(`${filename}: ${gzip.toLocaleString()} / ${numberLineBudget.toLocaleString()} gzip bytes.`);
  if (gzip > numberLineBudget) throw new Error(`${filename} exceeds its 16 KiB gzip budget.`);
}
