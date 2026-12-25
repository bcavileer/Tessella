import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { readRepos, selectRepos, syncCommands, upstreamState } from './fetch-reference-repos.mjs';

const repos = readRepos({
  repos: [
    { path: 'lean-checkers/lean4lean', github: 'digama0/lean4lean' },
    { path: 'complexity/group-iso.github.io', github: 'group-iso/group-iso.github.io' },
    { path: 'collections/atlas-lean', github: 'facebookresearch/atlas-lean', sparse: true },
  ],
});

test('the checked-in manifest is valid and has unique paths', () => {
  const manifest = JSON.parse(readFileSync(new URL('../references/references.json', import.meta.url), 'utf8'));
  const paths = readRepos(manifest).map((repo) => repo.path);
  assert.equal(new Set(paths).size, paths.length);
});

test('rejects paths that could escape references/repos', () => {
  assert.throws(() => readRepos({ repos: [{ path: '../evil', github: 'a/b' }] }), /Invalid repos entry/);
  assert.throws(() => readRepos({ repos: [{ path: 'a/b', github: 'a/b --upload-pack=x' }] }), /Invalid repos entry/);
});

test('selects by repository, topic folder or all, stopping at folder boundaries', () => {
  assert.equal(selectRepos(repos, ['all']).length, 3);
  assert.deepEqual(
    selectRepos(repos, ['lean-checkers']).map((repo) => repo.path),
    ['references/repos/lean-checkers/lean4lean'],
  );
  assert.equal(selectRepos(repos, ['references/repos/complexity/group-iso.github.io/']).length, 1);
  assert.throws(() => selectRepos(repos, ['lean']), /No reference repository/);
  assert.throws(() => selectRepos(repos, []), /Name a repository/);
});

test('large repositories clone without file contents and with a root-only checkout', () => {
  const [lean4lean, , atlas] = repos;
  assert.ok(syncCommands(atlas, { cloned: false })[0].includes('--filter=blob:none'));
  assert.ok(syncCommands(atlas, { cloned: false })[0].includes('--sparse'));
  assert.ok(!syncCommands(lean4lean, { cloned: false })[0].includes('--sparse'));
  assert.deepEqual(
    syncCommands(lean4lean, { cloned: true }).map((command) => command[3]),
    ['fetch', 'reset'],
  );
});

test('compares a clone with the upstream default-branch commit', () => {
  const local = 'a'.repeat(40);
  assert.equal(upstreamState(local, `${local}\tHEAD\n`), 'up to date');
  assert.equal(upstreamState(local, `${'b'.repeat(40)}\tHEAD\n`), 'upstream at bbbbbbb');
  assert.equal(upstreamState(local, ''), 'upstream unreachable');
});
