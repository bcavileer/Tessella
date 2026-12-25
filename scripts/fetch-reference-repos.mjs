#!/usr/bin/env node
// Clones or refreshes the reference repositories listed under "repos" in
// references/references.json into references/repos/ (gitignored), always at the
// latest commit of each default branch, with one commit of history. Entries marked
// "sparse" are large: they check out root files only and download file contents on
// demand. Nested submodules are never fetched and no repository scripts are run.
import { execFile, spawnSync } from 'node:child_process';
import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { promisify } from 'node:util';

const root = path.resolve(import.meta.dirname, '..');
export const reposDir = 'references/repos';

const segmentPair = /^(?!\.)[\w.-]+\/(?!\.)[\w.-]+$/;

/** Reads manifest entries into { path, url, sparse }, with paths under references/repos. */
export function readRepos(manifest) {
  return (manifest.repos ?? []).map(({ path: dir, github, sparse = false }) => {
    if (!segmentPair.test(dir) || !segmentPair.test(github)) {
      throw new Error(`Invalid repos entry: ${JSON.stringify({ path: dir, github })}`);
    }
    return { path: `${reposDir}/${dir}`, url: `https://github.com/${github}.git`, sparse };
  });
}

/** Selects entries by `all`, an exact path, or a topic folder. Paths may omit references/repos/. */
export function selectRepos(repos, targets) {
  if (targets.length === 0) throw new Error('Name a repository, a topic folder, or "all".');
  if (targets.includes('all')) return repos;
  return targets.flatMap((target) => {
    const wanted = target.replace(/\/+$/, '').replace(new RegExp(`^(${reposDir}/)?`), `${reposDir}/`);
    const matches = repos.filter((repo) => repo.path === wanted || repo.path.startsWith(`${wanted}/`));
    if (matches.length === 0) throw new Error(`No reference repository matches "${target}".`);
    return matches;
  });
}

/** Lists the git commands that bring one repository to its latest default-branch commit. */
export function syncCommands(repo, { cloned }) {
  if (!cloned) {
    const filter = repo.sparse ? ['--filter=blob:none', '--sparse'] : [];
    return [['git', 'clone', '--depth', '1', '--no-tags', '--single-branch', ...filter, repo.url, repo.path]];
  }
  return [
    ['git', '-C', repo.path, 'fetch', '--depth', '1', '--no-tags', 'origin', 'HEAD'],
    ['git', '-C', repo.path, 'reset', '--quiet', '--hard', 'FETCH_HEAD'],
  ];
}

function run([command, ...args]) {
  console.log(`$ ${command} ${args.join(' ')}`);
  const result = spawnSync(command, args, { cwd: root, stdio: 'inherit' });
  if (result.status !== 0) throw new Error(`${[command, ...args].join(' ')} failed with exit code ${result.status}.`);
}

/** Compares a clone's commit with `git ls-remote <url> HEAD` output. */
export function upstreamState(localCommit, lsRemote) {
  const upstream = lsRemote.split(/\s/)[0];
  if (!/^[0-9a-f]{40,64}$/.test(upstream)) return 'upstream unreachable';
  if (localCommit === upstream) return 'up to date';
  return `upstream at ${upstream.slice(0, 7)}`;
}

function localCommit(repo, format) {
  const log = spawnSync('git', ['-C', repo.path, 'log', '-1', `--format=${format}`], { cwd: root, encoding: 'utf8' });
  return log.status === 0 ? log.stdout.trim() : null;
}

async function status(repos, { remote }) {
  const lsRemote = promisify(execFile);
  const isCloned = (repo) => existsSync(path.join(root, repo.path, '.git'));
  const upstream = remote
    ? await Promise.all(
        repos.map((repo) =>
          !isCloned(repo)
            ? ''
            : lsRemote('git', ['ls-remote', repo.url, 'HEAD'], { cwd: root, timeout: 30_000 }).then(
                ({ stdout }) => stdout,
                () => '',
              ),
        ),
      )
    : [];
  repos.forEach((repo, index) => {
    const cloned = isCloned(repo);
    const head = cloned ? (localCommit(repo, '%h %cs') ?? 'unreadable clone') : 'not fetched';
    let line = `${head.padEnd(20)} ${repo.path}${repo.sparse ? ' (sparse)' : ''}`;
    if (remote && cloned) line += ` — ${upstreamState(localCommit(repo, '%H'), upstream[index])}`;
    console.log(line);
  });
}

const usage = `Usage: npm run fetch:repos -- <targets...>

Clones each target, or refreshes it to the latest upstream commit if already cloned.
Targets are "all", a repository such as lean-checkers/lean4lean, or a topic folder
such as lean-checkers. With no targets, lists every repository and its fetched commit.

  --remote [targets...]  List with each clone's upstream state. Downloads no files.`;

async function main(args) {
  if (args.includes('--help')) return console.log(usage);
  const remote = args.includes('--remote');
  const targets = args.filter((arg) => arg !== '--remote');
  const manifest = JSON.parse(readFileSync(path.join(root, 'references/references.json'), 'utf8'));
  const repos = readRepos(manifest);
  if (remote) return status(targets.length ? selectRepos(repos, targets) : repos, { remote });
  if (targets.length === 0) return status(repos, { remote });
  for (const repo of selectRepos(repos, targets)) {
    syncCommands(repo, { cloned: existsSync(path.join(root, repo.path, '.git')) }).forEach(run);
  }
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    await main(process.argv.slice(2));
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
