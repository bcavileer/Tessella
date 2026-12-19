# Agent guidance

- Keep generation separate from drawing.
- In a figure, computed values, tables, coordinates and dynamic readouts come
  from Lean, through an emitter that writes a generated, fingerprinted artifact. TypeScript owns
  controls, interpolation and rendering. Computing such a value in TypeScript
  needs the user's explicit approval, a unit test, and an honest note in the
  chapter's proof boundary. Static display text that restates a proved result
  is exempt.
- Before writing a component or helper that another figure could use, read
  `app/src/instrument-kit/README.md`. The kit holds parts, not finished
  figures. Move code there on its second use; do not copy it. Every kit export
  needs a caller outside its own tests.
- The default main track is under "Current focus" in `docs/ROADMAP.md`. It is
  a compass, not a lock.
- Tessella covers many areas of mathematics; tilings are only the first. Names,
  routes and site-level navigation must make sense for every subject, so
  anything specific to patterns or tilings belongs inside its series, not in the
  site chrome. The site header carries only the brand, the Books switcher and
  the theme. Name a site-level page for the noun it shows (book, chapter,
  instrument, proofs), not for a verb or metaphor.
- Don't advertise Lean or formal verification in general UI copy (intros,
  headings, series/book blurbs). Keep Lean references in the proofs page, proof
  boundaries, and chapters explicitly about proof.
- In mathematical prose, keep the subject on the mathematics—not Tessella. Don't
  present unfinished formalizations as "Tessella's claims" or place project work
  alongside open mathematical problems as if they were comparable. Mention
  formalization status only where relevant, such as a proof boundary, and
  describe it neutrally and precisely. Avoid defensive or smug asides that
  answer objections nobody raised (for example, "rather than a matter of
  opinion").
- Source lives in `app/src/` (see the Source layout section of
  `docs/ARCHITECTURE.md`). Content is the folder tree
  `content/<series>/<book>/chapters/<chapter>.ts`: write each name once as a
  record key, derive numbers from position, and cross files only by import.
  Never reference chapters by number in prose or URLs.
- The Lean project is in `proofs/`. From the repository root, use
  `lake -d proofs build`; run other Lake commands from `proofs/` or pass
  `-d proofs`.
- Cached Wikipedia reference pages are in `references/wikipedia/` (index at
  `references/index.md`; refresh with `npm run fetch:references`). Use
  them to check facts; never copy their CC BY-SA text into content or code.

See [architecture](docs/ARCHITECTURE.md) and [development](docs/DEVELOPMENT.md).

## Git safety

- Read-only Git inspection is allowed by default.
- Do not run a Git operation that changes the index, working tree, refs, configuration, or repository history unless the user explicitly requested that exact operation and approves that individual tool call through the runtime's approval prompt.
- Never stage, unstage, reset, restore, check out, clean, commit, or otherwise replace or discard existing staged or unstaged work as an assumed cleanup or recovery step. Make no changes to `.git` directly.
- If the runtime cannot present an enforceable per-call approval for the exact operation, stop and ask the user to run it themselves.
- Do not disable or modify the Git guard hooks without the user's explicit request. This guidance supplements the `preToolUse` hooks; it is not enforcement by itself.

## Test and verification workflow

Keep the feedback loop targeted and fail fast:

1. During active edits, run only the specific test file or case:
   - `npm test -- --bail=1 path/to/file.test.ts`
   - `npm test -- --bail=1 path/to/file.test.ts -t "test name"`
2. If a test fails, fix it and rerun only that failure:
   - `npm test -- --bail=1 path/to/file.test.ts -t "test name"`
   - `npm test -- --lastFailed --bail=1`
3. Whenever running more than one test file, pass `--bail=1`.
4. For ordinary client/geometry changes, use `npm test -- --bail=1` as the
   normal local verification ceiling, or target a Vitest project directly:
   - `npm run test:unit` — pure, zero-I/O `*.test.ts` logic tests
   - `npm run test:component` — `*.test.tsx` React component tests (`happy-dom` + Testing Library)
   - `npm run test:native` — `*.native.test.ts` Lean Wasm and filesystem-backed tests
   The optional Vitest changed-dependency filter is `npm test -- --changed --bail=1`;
   it does not select independent Playwright E2E or Lean checks, so run the
   matching E2E command directly (`npm run test:e2e`, `npm run test:e2e:runtime`,
   `npm run test:e2e:gpu`) when needed. Run `npm run check` once at the end
   when TypeScript changes require it.
5. Reserve `npm run test:all` for shared-core, cross-cutting infrastructure,
   or release-level changes, and run it only once at the end. It performs the
   full local verification pipeline and requires the Lean and Playwright
   toolchains. CI intentionally keeps its verification steps separate.

Changes to the Vite config, a Vite plugin, or the service worker need both
`npm run build` and `npm run test:pwa`.

Vitest discovers projects by filename convention in `vitest.config.ts`:
pure logic files end in `.test.ts`, React component tests end in `.test.tsx`,
and native/Wasm or filesystem-backed tests end in `.native.test.ts`.
`test:all` excludes the specialized `npm run native:leaks` check and
non-asserting benchmarks.
