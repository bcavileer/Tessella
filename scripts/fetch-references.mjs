#!/usr/bin/env node
// Caches the reference pages listed in references/references.json as Markdown under
// references/wikipedia/ (gitignored). Wikipedia text is CC BY-SA 4.0: read, verify
// and link it, but never copy it into Tessella content or code.
import { mkdir, readFile, readdir, rm, writeFile } from 'node:fs/promises';
import path from 'node:path';
import { setTimeout as sleep } from 'node:timers/promises';
import TurndownService from 'turndown';
import { gfm } from 'turndown-plugin-gfm';

const root = path.resolve(import.meta.dirname, '..');
const manifestPath = path.join(root, 'references/references.json');
const cacheDir = path.join(root, 'references');
const wikipediaDir = path.join(cacheDir, 'wikipedia');
const wiki = 'https://en.wikipedia.org';
const mscKey = 'Mathematics_Subject_Classification';
const userAgent = 'Tessella-references/1.0 (https://github.com/bcavileer/Tessella)';
const force = process.argv.includes('--force');
let nextRequestAt = 0;

async function get(url, as, retry = true) {
  await sleep(Math.max(0, nextRequestAt - Date.now()));
  nextRequestAt = Date.now() + 650;
  const response = await fetch(url, { headers: { 'User-Agent': userAgent, 'Api-User-Agent': userAgent } });
  if (response.status === 429 && retry) {
    const retryAfter = response.headers.get('Retry-After');
    const seconds = Number(retryAfter);
    const retryAt = retryAfter && (Number.isFinite(seconds) ? Date.now() + seconds * 1000 : Date.parse(retryAfter));
    nextRequestAt = Math.max(nextRequestAt, retryAt || Date.now() + 30_000);
    console.warn(`Wikipedia rate limit: retrying ${url} after ${Math.ceil((nextRequestAt - Date.now()) / 1000)}s`);
    await response.body?.cancel();
    return get(url, as, false);
  }
  if (!response.ok) throw new Error(`${response.status} ${response.statusText}: ${url}`);
  return as === 'json' ? response.json() : response.text();
}

const pageKey = (title) => title.trim().replaceAll(' ', '_');
const fileName = (key) => `${key.replaceAll('/', '∕')}.md`;

function wikiHref(href) {
  if (!href) return href;
  if (href.startsWith('./')) return `${wiki}/wiki/${href.slice(2)}`;
  if (href.startsWith('//')) return `https:${href}`;
  if (href.startsWith('/')) return `${wiki}${href}`;
  return href;
}

function markdownConverter() {
  const turndown = new TurndownService({
    headingStyle: 'atx',
    codeBlockStyle: 'fenced',
    bulletListMarker: '-',
  });
  turndown.use(gfm);
  turndown.remove(['style', 'link', 'meta', 'script']);
  const noise = ['navbox', 'shortdescription', 'mw-cite-backlink', 'mw-empty-elt', 'metadata', 'ambox', 'side-box', 'Z3988', 'mw-editsection'];
  turndown.remove((node) => noise.some((name) => node.classList?.contains(name)));
  turndown.addRule('math', {
    filter: 'math',
    replacement(_content, node) {
      let tex;
      try {
        tex = JSON.parse(node.getAttribute('data-mw')).body.extsrc.trim();
      } catch {
        tex = (node.getAttribute('alttext') ?? node.textContent).trim();
      }
      return node.getAttribute('display') === 'block' ? `\n\n$$\n${tex}\n$$\n\n` : `$${tex}$`;
    },
  });
  turndown.addRule('reference', {
    filter: (node) => node.nodeName === 'SUP' && node.classList.contains('reference'),
    replacement: (_content, node) => node.textContent.trim(),
  });
  turndown.addRule('link', {
    filter: (node) => node.nodeName === 'A' && node.getAttribute('href'),
    replacement(content, node) {
      const text = content.trim();
      return text ? `[${text}](${wikiHref(node.getAttribute('href'))})` : '';
    },
  });
  turndown.addRule('image', {
    filter: 'img',
    replacement: (_content, node) => `![${node.getAttribute('alt') ?? ''}](${wikiHref(node.getAttribute('src')).split('?')[0]})`,
  });
  return turndown;
}

async function cachedRevision(file) {
  try {
    const text = await readFile(file, 'utf8');
    return Number(/^revision: (\d+)$/m.exec(text)?.[1]);
  } catch {
    return undefined;
  }
}

async function wikipediaMetadata(key) {
  let url = `${wiki}/w/rest.php/v1/page/${encodeURIComponent(key)}/bare`;
  const visited = new Set();
  while (!visited.has(url)) {
    visited.add(url);
    const meta = await get(url, 'json');
    if (!meta.redirect_target) return meta;
    const target = new URL(meta.redirect_target, wiki);
    if (target.origin !== wiki) throw new Error(`Unexpected Wikipedia redirect target: ${target.href}`);
    url = target.href;
  }
  throw new Error(`Wikipedia redirect loop for ${key}`);
}

async function fetchWikipedia(key, turndown) {
  const meta = await wikipediaMetadata(key);
  const file = path.join(wikipediaDir, fileName(meta.key));
  const revision = meta.latest.id;
  if (!force && (await cachedRevision(file)) === revision) return { meta, file, fetched: false };

  const html = await get(`${wiki}/api/rest_v1/page/html/${encodeURIComponent(meta.key)}/${revision}`);
  const body = /<body[^>]*>([\s\S]*)<\/body>/i.exec(html)?.[1] ?? html;
  const url = `${wiki}/wiki/${meta.key}`;
  const header = [
    '---',
    `title: ${JSON.stringify(meta.title)}`,
    `source: ${url}`,
    `revision: ${revision}`,
    `revised: ${meta.latest.timestamp}`,
    `retrieved: ${new Date().toISOString()}`,
    `license: ${meta.license.title}`,
    '---',
    '',
    `# ${meta.title}`,
    '',
    `> Source: [${meta.title}](${url}) ([revision ${revision}](${wiki}/w/index.php?oldid=${revision})), Wikipedia contributors, ` +
      `[${meta.license.title}](${meta.license.url}). Reference copy only — do not paste into Tessella.`,
    '',
  ].join('\n');
  await writeFile(file, `${header}\n${turndown.turndown(body).trim()}\n`);
  return { meta, file, fetched: true };
}

async function mscAreaTitles(file) {
  const markdown = await readFile(file, 'utf8');
  const [, afterHeading] = markdown.split(/^## First-level areas[ \t]*\r?$/m, 2);
  if (afterHeading === undefined) throw new Error(`Missing First-level areas section in ${path.relative(root, file)}`);
  const [section] = afterHeading.split(/^#{1,2} /m, 1);

  const titles = new Set();
  for (const [, target] of section.matchAll(/\]\(https:\/\/en\.wikipedia\.org\/wiki\/((?:[^\s()]+|\([^()]*\))+)\)/g)) {
    titles.add(pageKey(decodeURIComponent(target.split('#', 1)[0])));
  }
  if (!titles.size) throw new Error(`No First-level areas article links in ${path.relative(root, file)}`);
  return titles;
}

const manifest = JSON.parse(await readFile(manifestPath, 'utf8'));
await mkdir(wikipediaDir, { recursive: true });
const turndown = markdownConverter();
const titles = new Set((manifest.wikipedia ?? []).map(pageKey));
const entries = new Map();
for (const title of titles) {
  const result = await fetchWikipedia(title, turndown);
  console.log(`${result.fetched ? 'fetched' : 'current'}  ${path.relative(root, result.file)}`);
  entries.set(result.file, result);
  if (result.meta.key === mscKey) {
    for (const areaTitle of await mscAreaTitles(result.file)) titles.add(areaTitle);
  }
}

const kept = new Set([...entries.keys()].map((file) => path.basename(file)));
for (const name of await readdir(wikipediaDir)) {
  if (!kept.has(name)) {
    await rm(path.join(wikipediaDir, name));
    console.log(`removed  ${path.join('references/wikipedia', name)}`);
  }
}

const index = [
  '# Reference cache',
  '',
  'Generated by `npm run fetch:references` from `references/references.json`. Wikipedia pages are',
  'CC BY-SA 4.0: use them to read, verify and link, and write original prose.',
  '',
  '## Wikipedia',
  '',
  ...Array.from(entries.values(), ({ meta, file }) => `- [${meta.title}](wikipedia/${encodeURI(path.basename(file))}) — revision ${meta.latest.id}`),
  '',
].join('\n');
await writeFile(path.join(cacheDir, 'index.md'), index);
