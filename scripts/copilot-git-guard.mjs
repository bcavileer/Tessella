import { readFileSync, realpathSync } from 'node:fs';
import { fileURLToPath } from 'node:url';

const ASK = {
  permissionDecision: 'ask',
  permissionDecisionReason:
    'This operation may change Git state. Approve only if the user explicitly requested this exact operation.',
};

const DENY = {
  permissionDecision: 'deny',
  permissionDecisionReason:
    'The Git guard could not safely interpret this tool request, so it was blocked.',
};

const SHELL_TOOL = /(?:bash|powershell|terminal|shell|command)/i;
const FILE_TOOL = /^(?:create|edit|write|write_file|apply_patch|str_replace_editor)$/i;
const GIT_REFERENCE = /\bgit(?:\.exe)?\b/i;
const GIT_ENVIRONMENT =
  /\bGIT_(?:INDEX_FILE|DIR|WORK_TREE|COMMON_DIR|OBJECT_DIRECTORY|ALTERNATE_OBJECT_DIRECTORIES)\b/i;
const GIT_METADATA_PATH = /(?:^|[\\/])\.git(?:[\\/]|$)/i;

function commandFromArgs(args) {
  if (typeof args === 'string') return args;
  if (!args || typeof args !== 'object' || Array.isArray(args)) return undefined;

  for (const key of ['command', 'commandLine', 'command_line', 'cmd', 'script', 'input']) {
    if (typeof args[key] === 'string') return args[key];
  }
  return undefined;
}

function tokenizeSimpleCommand(command) {
  if (/[;&|<>`$()\n\r*?#]/.test(command)) return undefined;

  const tokens = [];
  let token = '';
  let quote;
  let escaped = false;

  for (const character of command.trim()) {
    if (escaped) {
      token += character;
      escaped = false;
    } else if (character === '\\' && quote !== "'") {
      escaped = true;
    } else if (quote) {
      if (character === quote) quote = undefined;
      else token += character;
    } else if (character === '"' || character === "'") {
      quote = character;
    } else if (/\s/.test(character)) {
      if (token) {
        tokens.push(token);
        token = '';
      }
    } else {
      token += character;
    }
  }

  if (escaped || quote) return undefined;
  if (token) tokens.push(token);
  return tokens;
}

function isReadOnlyGitCommand(command) {
  const tokens = tokenizeSimpleCommand(command);
  if (!tokens?.length || !/^git(?:\.exe)?$/i.test(tokens[0])) return false;

  let index = 1;
  while (tokens[index] === '--no-pager' || tokens[index] === '--no-optional-locks') index += 1;

  const subcommand = tokens[index]?.toLowerCase();
  const args = tokens.slice(index + 1);
  if (!subcommand) return false;
  if (
    args.some((arg) =>
      /^(?:-o.*|--output(?:=|$)|--ext-diff|--textconv|--filters|--filter=|--index-output(?:=|$)|--lock-index|--refresh|--add|--remove|--replace|--cacheinfo|--force|--exec-path|--config-env)$/i.test(
        arg,
      ),
    )
  ) {
    return false;
  }

  if (subcommand === 'branch') {
    const listingOptions = new Set([
      '-a',
      '--all',
      '-l',
      '--list',
      '-r',
      '--remotes',
      '--show-current',
    ]);
    return args.length === 0 || args.every((arg) => listingOptions.has(arg));
  }

  if (subcommand === 'remote') {
    return args.length === 0 || args.length === 1 && (args[0] === '-v' || args[0] === '--verbose');
  }

  if (subcommand === 'tag') {
    return args.length === 0 || args.length === 1 && (args[0] === '-l' || args[0] === '--list');
  }

  return new Set([
    'status',
    'diff',
    'log',
    'show',
    'rev-parse',
    'ls-files',
    'grep',
    'cat-file',
    'ls-tree',
    'diff-tree',
    'rev-list',
    'merge-base',
    'for-each-ref',
    'check-ignore',
  ]).has(subcommand);
}

function pathsFromArgs(toolName, args) {
  const paths = [];
  const targetKey = /^(?:file_?path|filename|file_?name|path|target|uri)$/i;

  function visit(value, key = '') {
    if (typeof value === 'string') {
      if (targetKey.test(key)) paths.push(value);
      return;
    }
    if (Array.isArray(value)) {
      for (const entry of value) visit(entry);
      return;
    }
    if (!value || typeof value !== 'object') return;

    for (const [childKey, childValue] of Object.entries(value)) {
      visit(childValue, childKey);
    }
  }

  let patchText;
  if (toolName.toLowerCase() === 'apply_patch') {
    if (typeof args === 'string') {
      patchText = args;
    } else if (args && typeof args === 'object' && !Array.isArray(args)) {
      patchText = ['patch', 'input', 'diff']
        .map((key) => args[key])
        .find((value) => typeof value === 'string');
    }
  }

  if (typeof patchText === 'string') {
    for (const match of patchText.matchAll(/^\*\*\* (?:Add|Update|Delete) File: (.+)$/gm)) {
      paths.push(match[1].trim());
    }
  } else {
    visit(args);
  }

  return paths;
}

export function decidePreToolUse(event) {
  if (!event || typeof event !== 'object') return DENY;

  const toolName = event.toolName ?? event.tool_name;
  const args = event.toolArgs ?? event.tool_input;
  if (typeof toolName !== 'string' || !toolName) return DENY;

  if (SHELL_TOOL.test(toolName)) {
    const command = commandFromArgs(args);
    if (typeof command !== 'string') return DENY;

    const referencesGit =
      GIT_REFERENCE.test(command) ||
      GIT_ENVIRONMENT.test(command) ||
      GIT_METADATA_PATH.test(command);
    if (!referencesGit || isReadOnlyGitCommand(command)) return {};
    return ASK;
  }

  if (FILE_TOOL.test(toolName)) {
    const paths = pathsFromArgs(toolName, args);
    if (paths.length === 0) return ASK;
    if (paths.some((path) => GIT_METADATA_PATH.test(path.replace(/\\/g, '/')))) {
      return ASK;
    }
  }

  if (/(?:^|[_./:-])git(?:$|[_./:-])/i.test(toolName)) return ASK;
  return {};
}

if (
  process.argv[1] &&
  realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url))
) {
  try {
    const event = JSON.parse(readFileSync(0, 'utf8'));
    process.stdout.write(JSON.stringify(decidePreToolUse(event)));
  } catch {
    process.stdout.write(JSON.stringify(DENY));
  }
}
