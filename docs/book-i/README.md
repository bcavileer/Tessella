# Book I handoff: Tilings & Symmetry

This folder holds everything needed to turn the Book I mockups into real pages in
Tessella. Read this file first, then [OUTLINE.md](OUTLINE.md).

- Branch: `book-i-prototype`, cut from `main` at `282a0f7` (Prove 5D Penrose cut-and-project plane tiling).
- Status: design and content only. No application code has changed on this branch yet.
- Goal of the next step: build a first working slice (one home page, one Part page, one Chapter page) inside the existing app, with tests passing.

## 1. What Book I is

Tessella becomes a library of interactive books. Each book covers one area of
mathematics. Book I, *Tilings & Symmetry*, teaches how a few simple local rules
build patterns that cover the plane, and every figure says what Lean has proved
about it. More books (other areas of mathematics) may follow, so the structure
must not be tiling-specific.

Puzzles are optional, for learning only, and never block content.

## 2. Files in this folder

| Path | What it is | How to use it |
| --- | --- | --- |
| `OUTLINE.md` | The full Book I outline: Part A lists parts and chapters, Part B gives each chapter's text | The only source of reader-facing prose. Copy from it; do not paraphrase. |
| `design/screens/1-phone-home.dc.html` | Book home, phone width | Layout reference |
| `design/screens/2-phone-part.dc.html` | Part 3 page, phone width | Layout reference |
| `design/screens/3-phone-chapter.dc.html` | Chapter 1.2 page with Figure 1.2 (dial) and an Exercise | Layout and interaction reference |
| `design/screens/4-tablet-chapter.dc.html` | Chapter 3.4 page with Figure 3.4 (1D slice demo) beside the text | Layout and interaction reference |
| `design/screens/5-desktop-home.dc.html` | Book home, desktop width | Layout reference |
| `design/emblems/part-1.svg` … `part-6.svg` | One emblem per Part, with accessible labels | Use directly |
| `design/groups-notebook.html` | Earlier standalone prototype of four symmetry lessons | Reference for Figures 1.1, 1.2, 1.5 and 2.3. Its wording predates the copy rules below; do not copy its text. |

### About the `.dc.html` screen files

They come from a Claude design canvas. They are ordinary HTML with a small
template layer, so they do **not** run on their own:

- `{{name}}` is a value computed in the `class Component` script at the bottom of each file.
- `<sc-for list="{{items}}" as="item">` repeats its contents; `<sc-if>` is a conditional.
- `onClick="{{handler}}"` binds an event to a function from the same script.
- `<script src="./support.js">` is the canvas runtime and is not included.

Read them as a spec: structure, spacing, colours, copy and behaviour are all in
the markup. Rebuild them as React components; do not try to load them.

The interactive canvas these came from is private to the project owner:
https://claude.ai/artifact/Hqx7vp7hbKQ7UPtU8KGBvR

## 3. Vocabulary (use exactly these words)

| Term | Meaning | Example |
| --- | --- | --- |
| Tessella | The product | Title in the header |
| Book | A top-level area of mathematics | Book I · Tilings & Symmetry |
| Part | A themed group of chapters inside a Book (Book I has six) | Part 1 · Symmetry |
| Chapter | One lesson | 1.2 Clock turns |
| Figure | The interactive or drawn element in a chapter, numbered like its chapter | Figure 1.2 |
| Field note | Historical context: who found it, and when | 1801 · Carl Friedrich Gauss set out clock arithmetic in 1801. |
| Proof | The formal verification block, with a status of Proved or Open | Proved: Lean proves that… |
| Exercise | An optional puzzle; always has a Show the answer control | Exercise |
| Terms | Official names for further reading | Terms |

Reserve **plane** for the mathematical 2D plane only. Never use **tome**.

`OUTLINE.md` predates this vocabulary and still says "plane" and "tome" for
structure. When copying from it, make only these substitutions and change
nothing else:

| Outline says | Write |
| --- | --- |
| Plane N (a section) | Part N |
| "The tome answers one question…" | "Book I answers one question…" |
| "This plane explains how…" | "This part explains how…" |
| "The last plane steps back…" | "The last part steps back…" |
| "It is organised as six planes, each a surface…" | Leave this sentence out |
| "You do:" prefix | Drop the prefix; the sentence becomes the Figure caption |
| "In Tessella:" | Becomes the Proof block (see section 5) |

## 4. Copy rules (strict)

1. **Source text only.** Reader-facing prose comes from `OUTLINE.md` or from
   the project owner. Do not invent subtitles, taglines, onboarding text or
   explanatory filler.
2. **No status or roadmap language in the UI.** Nothing like "lesson to
   write", "on the roadmap", "not started", "2 ready", "roadmap 3.2", or notes
   about what is not built yet. Treat the UI as a finished publication.
   The chapter status data in `OUTLINE.md` is for planning only and must never
   be rendered.
3. **No meta-commentary in the UI.** Notes about layout or responsive
   behaviour belong in code comments or docs, never on screen.
4. **Bare chrome.** Short functional labels only: chapter titles, Previous,
   Next, Step forward, Show the answer, Describe, Settings. No "You do:", no
   "Read your way".
5. **Placeholders, not filler.** When a slot needs text the outline does not
   have, render a terse bracketed placeholder such as `[Exercise]`,
   `[Body]`, `[Terms]`, `[Part summary]` or `[Proved / Open]`.
6. **Do not rewrite mathematical content.** Fix factual errors only after
   confirming them with the owner.

## 5. Screens

All pages scroll as one page. The top bar stays pinned. Widths are fluid: the
phone, tablet and desktop screens are the same pages at different widths.

### Book home (`1-phone-home`, `5-desktop-home`)

1. Top bar: `Tessella` (links home), Search button, `Aa` (text and display settings).
2. Cover band (dark, with the faint rhombus pattern and the Part 3 emblem):
   - `Tessella` (h1)
   - `Book I · Tilings & Symmetry`
   - Intro: "Book I answers one question: how do simple local rules produce patterns that cover the whole plane?"
   - Buttons: `Open Book I` (jumps to the Parts list), `Continue: <last chapter>` (from saved reading position).
3. `Parts`: six cards. Each shows its emblem, `Part N · K chapters`, the Part name, and the first sentence of that Part's intro from `OUTLINE.md`. Desktop cards also list the first three chapter titles and an `Open Part N` link.
4. `Field notes`: dated notes, a horizontal scroller on phone, a row on desktop. Each is a field note sentence copied from a chapter in `OUTLINE.md`. The mockup uses 1619, 1801, 1974, 1982 and 2023.
5. `Settings`: Plain pages, Larger text, Calm motion, Describe pictures; each an on/off switch (`aria-pressed`).

### Part page (`2-phone-part`)

1. Top bar with a back link to `Book I`.
2. Cover band: emblem, `Part 3`, the Part name (h1), the full Part intro from `OUTLINE.md`, `Begin at 3.1`.
3. `Chapters`: an ordered list of chapter number and title, each a link. No status badges.
4. `[Part summary]` placeholder.
5. `Next part` card: emblem and `Part 4 · Tilings that move`.

### Chapter page (`3-phone-chapter`, `4-tablet-chapter`)

1. Top bar with a back link to the Part.
2. `Part N · Chapter M of K`, then the chapter title (h1).
3. The chapter's idea paragraph, verbatim from `OUTLINE.md`.
4. **Figure N.M**: the interactive, with its caption below it (the outline's "You do" sentence). On wider screens the Figure sits in a column beside the text and stays in view while the text scrolls; on a phone it sits between paragraphs.
5. Extra sections as placeholders: `[Section heading]` and `[Body]`.
6. Field note: the year in large type, then the sentence from `OUTLINE.md`.
7. **Proof** block. Show a status of Proved or Open, each with an icon **and** a word (never colour alone). Statements must come from existing Lean evidence, see section 7. Where the outline gives no status, show `[Proved / Open]`.
8. **Exercise** (optional): `[Exercise]` prompt, answer choices if any, feedback (`[Feedback]`), and `Show the answer` (reveals `[Answer]`). Never blocks the page.
9. `[Terms]` box.
10. Previous and Next chapter links with full titles.

## 6. Figures in the mockups

### Figure 1.2: the four-hour dial (chapter 1.2 Clock turns)

A square with coloured corners (coral, gold, blue, teal from top-left
clockwise) inside a dial marked 0 to 3, with a dashed outline of the starting
square. `Step forward` and `Step back` change an integer `steps`; the square's
rotation is `steps × 90°`, accumulated (not reduced modulo 4) so the
animation never spins backwards. The readout is `Position (steps mod 4)`,
announced with `aria-live="polite"`. Under reduced motion the turn is instant.
The same component should take the number of positions as a prop (4, 6, 8, 10)
to serve the square, hexagon, Ammann–Beenker and Penrose clocks; see the clock
lesson in `design/groups-notebook.html`.

### Figure 3.4: a slanted strip across a square grid (chapter 3.4)

A one-dimensional teaching model of cut-and-project. It is an illustration,
not Tessella's Lean generator, and it must not carry a proof claim of its own.

```text
φ = (1 + √5) / 2
grid points (i, j), i = 0…14, j = 0…10
shift s ∈ [0, 1] from the slider; c = −0.2 − s
a point is inside the strip when  c ≤ j − i/φ < c + φ
sort the inside points by i + j and join them into a staircase
each step is L (long, horizontal) or S (short, vertical)
```

Show the L/S sequence below the figure, announced with `aria-live`. For every
shift, no two S steps are adjacent. The exact drawing code is in the script at
the bottom of `design/screens/4-tablet-chapter.dc.html`.

### Real tilings in later chapters

For chapters that show an actual tiling, reuse the existing renderer rather
than drawing a new one: `client/src/components/tiling-canvas.tsx`, driven by
the same state that `client/src/lib/permalink.ts` encodes. A Figure is then a
canvas opened at a fixed tiling, zoom and rotation.

## 7. Where the existing code helps

| Need | Existing code |
| --- | --- |
| Routing | `client/src/App.tsx` uses `wouter`; add routes beside `/` and `/e8` |
| Rendering a tiling in a Figure | `client/src/components/tiling-canvas.tsx`, `client/src/lib/tiling-algorithms.ts` |
| Deep links to an exact view | `client/src/lib/permalink.ts` |
| Proof block statements | `client/src/lib/tiling-proof-scope.ts` (theorem names, links and limitations per tiling) and `proofs/README.md` |
| Existing per-tiling text | `client/src/lib/tiling-education.ts` (not Book I copy; do not mix the two) |
| UI primitives | `client/src/components/ui/*` (shadcn/Radix) |
| Fonts | `tailwind.config.ts`: Instrument Sans (body) and Newsreader (display) |

## 8. Suggested first slice

Build the smallest version that works end to end, then stop for review.

1. **Content model.** Add `client/src/lib/book/book-i.ts`: a typed list of the
   six Parts and their chapters, with only the fields the screens need
   (`id`, `title`, `idea`, `figureCaption`, `fieldNote`, `proof`). Fill it from
   `OUTLINE.md` for Part 1, Part 3, chapter 1.2 and chapter 3.4; leave other
   chapters as titles only. Add a unit test that fails if any rendered string
   contains `roadmap`, `lesson to write`, `not started`, `ready`, `tome` or
   `You do`.
2. **Routes.** `/book/1` (Book home), `/book/1/part/:part`,
   `/book/1/chapter/:chapter` (for example `/book/1/chapter/1.2`). Keep the
   existing atlas at `/` unchanged.
3. **Pages.** Book home, Part page and Chapter page as in section 5, using the
   emblems in `design/emblems/`.
4. **Figures.** Figure 1.2 and Figure 3.4 as in section 6.
5. **Verify.** `npm test -- --bail=1` and `npm run check`, following
   `AGENTS.md`. Then open a pull request into `main` for review. Do not merge,
   deploy or push to `main`.

Acceptance:

- Every reader-facing sentence can be found in `OUTLINE.md` (after the
  substitutions in section 3) or is a bracketed placeholder.
- No status or roadmap language appears anywhere in the rendered UI.
- All controls are real buttons, links or inputs, at least 44 px, with visible
  focus; every Figure has a text description; status uses an icon and a word.
- Pages scroll normally at 390 px, 1024 px and 1440 px wide.
- The existing atlas and its tests are unaffected.

## 9. Fixes to make in the existing app

These are content errors found while preparing Book I. Each is small; confirm
with the owner before changing behaviour.

- `client/src/lib/tilings/index.ts`: elongated triangular has
  `symmetryGroup: 'pmm'`. Standard references give **cmm**.
- `client/src/lib/tilings/index.ts` and `client/src/lib/tiling-education.ts`:
  snub square is described as having left- and right-handed mirror forms, and
  offers a Handedness control. Its group, **p4g**, contains reflections, so its
  mirror image is the same tiling. Snub hexagonal (p6) is the only uniform
  tiling that differs from its mirror image. Changing the control also touches
  `snubChirality` in permalinks and `generator-backends.ts`.

## 10. Open decisions for the owner

1. **Chapter numbering.** `OUTLINE.md` has 46 chapters (so 1.2 is *Clock
   turns* and 3.4 is *Slicing a higher-dimensional grid*). An earlier 26-chapter
   draft numbered them differently (1.2 *Clocks inside the table*, 3.3 *Slices
   of higher-dimensional grids*). The mockups follow the 46-chapter outline.
2. **Fonts.** The mockups use Atkinson Hyperlegible (body, designed for low
   vision) and Cormorant Garamond (display). The app uses Instrument Sans and
   Newsreader. Pick one pair for Book I.
3. **Look.** Dark cover band with brass accents and warm paper pages, versus
   the atlas's current look.
4. **Facts to check.** The table at the end of `OUTLINE.md` lists field-note
   dates and names still to verify before publishing.

## 11. Design tokens from the mockups

| Token | Value | Use |
| --- | --- | --- |
| Paper | `#F6F1E6` | Page background |
| Card | `#FFFDF7` | Cards and Proof block |
| Note | `#EFE6D2` | Field notes |
| Rule | `#D9CFBA`, `#E2D8C3` | Borders and dividers |
| Ink | `#1E1B16` | Body text |
| Muted ink | `#5A5246`, `#3D372E` | Secondary text (passes 4.5:1 on paper) |
| Cover | `#1A1F2B` | Top bar, cover band, Figure panels |
| Brass | `#E8C873` (on cover), `#7A4E0E` (on paper) | Accents and links |
| Proved | `#0B5A54` | Proved status, with a check icon |
| Exercise | `#A83A1A` | Exercise heading and border |
| Focus | `#3A6EA5`, 3 px outline | Keyboard focus |

Corner radii: 12 px controls, 14–16 px cards. Minimum target: 44 px.
