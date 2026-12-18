# Instrument kit

Shared parts for chapter instruments. An instrument itself lives beside its
book, under `content/<series>/<book>/instruments/`. Read this list before
writing a component or helper that another figure might also need.

## Rules

1. **Parts, not figures.** A kit export is something a figure composes. A
   component that owns reader-facing words, a verdict, or its own experiment
   state is a figure and stays beside its chapter.
2. **Exact values arrive as data.** Kit parts draw and handle input. Tick
   positions, fractions, coordinates and readout values are passed in, read
   from a Lean-emitted table. Nothing in the kit generates them.
3. **Promote on the second use, by moving.** When a second figure needs
   something a first figure already has, move it here and update the first
   caller. Do not copy it, and do not add a part for a use that has not
   arrived.
4. **Every export has a caller outside its own tests.** Remove what nothing
   uses; Git history keeps it.

## Parts

### [drafting-stage.tsx](drafting-stage.tsx)

- `DraftingStage`: the surface a figure's SVG sits on. Tracks pointer
  captures for the handles inside it and calls `onKeyReset` on Escape.
- `useDraftingStagePointerCapture`: capture and release for a new draggable
  part inside a stage.
- `SvgTag`: a boxed text tag placed in drawing units.
- `ArrowHead`: an arrowhead at the end of a segment; draws nothing when the
  segment is too short to carry one.
- `DRAFTING_STAGE_CLASS`: the stage's default sizing classes.

### [motion-overlay.tsx](motion-overlay.tsx)

- `MotionOverlay`: an SVG with fixed reference geometry, a copy moved by a
  transform, and annotations. Reports drags on the sheet in drawing
  coordinates as a `SheetDragEvent`.
- `DragHandle`: a draggable, focusable handle. Keeps the grab offset while
  dragging, sends coarse arrow-key nudges and fine ones with Shift, calls
  `onKeySnap` on Enter or Space, and shows a focus ring. Takes an accessible
  label and value text.

### [instrument-chrome.tsx](instrument-chrome.tsx)

- `InstrumentFrame`: the figure and its caption; Escape anywhere inside
  resets.
- `InstrumentToolbar`: a set of modes as radio buttons, with Reset.
- `InstrumentScrubber`: a labelled range slider with a formatted value.
  `onRelease` fires when a pointer lets go.
- `InstrumentLegend`, `InstrumentHint`: the legend row and the one-line
  instruction under a stage.
- `InstrumentReadout`: a summary line plus a `role="status"` verdict and
  explanation.

### [snap.ts](snap.ts)

- `snapScalar`, `snapAngle`, `snapPoint`: snap a value, an angle or a point
  to a target within a capture distance. Each result says whether it snapped
  and whether the input was already exact, so a caller can tell a match from a
  near miss.

## Not a part: the number-line stage

[number-line-stage.tsx](number-line-stage.tsx) and
[number-line-model.ts](number-line-model.ts) are a complete figure: a number
line with pan, zoom, a draggable marker, and its own hint and verdict text. It
takes its tick positions as data and chooses which to draw at the current
zoom. No chapter uses it, so it breaks rules 1 and 4.

Do not embed it in a chapter. When a figure needs a number line, take the
piece it needs out as a part (an axis that draws supplied ticks, a fraction
with its label, a nearest-target snap) and build the figure beside its
chapter.
