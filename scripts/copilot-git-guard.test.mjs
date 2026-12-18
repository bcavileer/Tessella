import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import test from 'node:test';
import { decidePreToolUse } from './copilot-git-guard.mjs';

const hookScript = fileURLToPath(new URL('./copilot-git-guard.mjs', import.meta.url));
const ask = (event) => {
  assert.equal(decidePreToolUse(event).permissionDecision, 'ask');
};

test('allows ordinary tools and safe read-only Git inspection', () => {
  assert.deepEqual(decidePreToolUse({ toolName: 'bash', toolArgs: { command: 'npm test' } }), {});
  assert.deepEqual(decidePreToolUse({ toolName: 'bash', toolArgs: { command: 'git status --short' } }), {});
  assert.deepEqual(decidePreToolUse({ toolName: 'bash', toolArgs: { command: 'git diff --cached --stat' } }), {});
  assert.deepEqual(decidePreToolUse({ toolName: 'bash', toolArgs: { command: 'git --no-pager log -5 --oneline' } }), {});
  assert.deepEqual(decidePreToolUse({ toolName: 'edit', toolArgs: { filePath: '.gitignore' } }), {});
});

test('asks before Git writes, shell chains, and ambiguous Git commands', () => {
  ask({ toolName: 'bash', toolArgs: { command: 'git add -A' } });
  ask({ toolName: 'bash', toolArgs: { command: 'git reset --hard' } });
  ask({ toolName: 'bash', toolArgs: { command: 'git checkout -- file.ts' } });
  ask({ toolName: 'bash', toolArgs: { command: 'git status && git reset --hard' } });
  ask({ toolName: 'bash', toolArgs: { command: 'git branch -D old-branch' } });
  ask({ toolName: 'bash', toolArgs: { command: 'git log -o/tmp/output' } });
  ask({ toolName: 'bash', toolArgs: { command: 'git show-ref --delete refs/heads/old' } });
});

test('asks before shell or file tools directly targeting Git metadata', () => {
  ask({ toolName: 'bash', toolArgs: { command: 'rm -f .git/index' } });
  ask({ toolName: 'edit', toolArgs: { filePath: '.git/index' } });
  ask({
    toolName: 'apply_patch',
    toolArgs: '*** Begin Patch\n*** Update File: .git/config\n',
  });
  ask({
    toolName: 'apply_patch',
    toolArgs: { patch: '*** Begin Patch\n*** Update File: .git/index\n' },
  });
});

test('blocks unparseable shell events conservatively', () => {
  assert.equal(decidePreToolUse({ toolName: 'bash', toolArgs: {} }).permissionDecision, 'deny');
  assert.equal(decidePreToolUse(null).permissionDecision, 'deny');
});

test('reads hook events from stdin and emits one decision object', () => {
  const result = spawnSync(process.execPath, [hookScript], {
    encoding: 'utf8',
    input: JSON.stringify({
      tool_name: 'bash',
      tool_input: { command: 'git reset --hard' },
    }),
  });

  assert.equal(result.status, 0);
  assert.deepEqual(JSON.parse(result.stdout), {
    permissionDecision: 'ask',
    permissionDecisionReason:
      'This operation may change Git state. Approve only if the user explicitly requested this exact operation.',
  });
  assert.equal(result.stderr, '');
});
