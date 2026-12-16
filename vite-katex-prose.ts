import { readdir, readFile } from 'node:fs/promises';
import path from 'node:path';
import katex from 'katex';
import postcss from 'postcss';
import ts from 'typescript';
import type { Plugin } from 'vite';
import { parseProse } from './app/src/content/prose-syntax.ts';

const VIRTUAL_ID = 'virtual:tessella-katex';
const RESOLVED_VIRTUAL_ID = `\0${VIRTUAL_ID}`;
const PROSE_FIELDS = new Set(['body', 'fieldNote', 'idea', 'open', 'proved', 'upcomingNote']);

async function chapterFiles(directory: string): Promise<string[]> {
  const files: string[] = [];
  for (const entry of await readdir(directory, { withFileTypes: true })) {
    const filename = path.join(directory, entry.name);
    if (entry.isDirectory()) files.push(...await chapterFiles(filename));
    else if (entry.isFile() && entry.name.endsWith('.ts') && filename.includes(`${path.sep}chapters${path.sep}`)) {
      files.push(filename);
    }
  }
  return files;
}

function stringValues(node: ts.Expression): string[] {
  if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) return [node.text];
  if (ts.isArrayLiteralExpression(node)) {
    return node.elements.flatMap((element) => ts.isExpression(element) ? stringValues(element) : []);
  }
  return [];
}

function proseValues(source: string, filename: string): string[] {
  const sourceFile = ts.createSourceFile(filename, source, ts.ScriptTarget.Latest, true);
  const values: string[] = [];
  const visit = (node: ts.Node) => {
    if (ts.isPropertyAssignment(node)) {
      const name = node.name;
      const key = ts.isIdentifier(name) || ts.isStringLiteral(name) ? name.text : '';
      if (PROSE_FIELDS.has(key)) values.push(...stringValues(node.initializer));
    }
    ts.forEachChild(node, visit);
  };
  visit(sourceFile);
  return values;
}

function compileKatexCss(code: string): string {
  const root = postcss.parse(code);
  let retainedFonts = 0;
  root.walkDecls('src', (declaration) => {
    const sources = declaration.value.split(/\s*,\s*/).filter((source) => /\.woff2(?:["')\s]|$)/.test(source));
    retainedFonts += sources.length;
    if (sources.length === 0) declaration.remove();
    else declaration.value = sources.join(', ');
  });
  if (retainedFonts === 0) throw new Error('KaTeX stylesheet contains no WOFF2 font sources.');
  return root.toString();
}

export function katexProsePlugin(sourceRoot: string): Plugin {
  const contentRoot = path.join(sourceRoot, 'app/src/content');
  return {
    name: 'tessella-katex-prose',
    enforce: 'pre',
    resolveId(source) {
      return source === VIRTUAL_ID ? RESOLVED_VIRTUAL_ID : undefined;
    },
    async load(id) {
      if (id !== RESOLVED_VIRTUAL_ID) return undefined;
      const compiled: Record<string, string> = {};
      for (const filename of await chapterFiles(contentRoot)) {
        this.addWatchFile(filename);
        const source = await readFile(filename, 'utf8');
        for (const prose of proseValues(source, filename)) {
          let tokens;
          try {
            tokens = parseProse(prose);
          } catch (error) {
            throw new Error(`${path.relative(sourceRoot, filename)}: ${error instanceof Error ? error.message : String(error)}`);
          }
          for (const token of tokens) {
            if (token.kind !== 'math') continue;
            try {
              compiled[token.tex] = katex.renderToString(token.tex, {
                output: 'htmlAndMathml',
                strict: 'error',
                throwOnError: true,
              });
            } catch (error) {
              throw new Error(
                `${path.relative(sourceRoot, filename)}: invalid inline TeX "${token.tex}": ${error instanceof Error ? error.message : String(error)}`,
              );
            }
          }
        }
      }
      return `export const COMPILED_MATH = ${JSON.stringify(compiled)};`;
    },
    transform(code, id) {
      if (id.replaceAll('\\', '/').endsWith('/node_modules/katex/dist/katex.min.css')) {
        return { code: compileKatexCss(code), map: null };
      }
      return undefined;
    },
  };
}
