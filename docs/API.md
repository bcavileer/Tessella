# Wallpaper and inspection API

Run the local Cloudflare Worker with `npx wrangler dev --local`.

## Wallpaper

```bash
curl -o wallpaper.png 'http://localhost:8787/wallpaper?tiling=penrose&penroseType=P3&width=1920&height=1080&format=png'
```

`format` is `png` (default), `jpeg`, or `svg`; dimensions default to
1920 × 1080 and are limited to 3840 pixels per side and 8,294,400 pixels total.
Very dense views and pan positions outside ±10,000 are rejected.

View and appearance parameters are `tiling`, `zoom`, `panX`, `panY`,
`colorScheme`, `customPalette`, `motion`, `renderStyle`, `showGridLines`,
`tileSize`, `rotation` and `tileSpacing`. Pattern parameters are
`truncationLevel`, `triangleType`, `hexOrientation`, `penroseType`,
`iterations`, `snubChirality`, `ammannConstruction`, `phasonX` and
`phasonY`. Pattern parameters the selected tiling does not use are accepted
and ignored. Ammann–Beenker defaults to `cut-and-project`;
`ammannConstruction=multigrid` selects the older construction. Phason
values are integer multiples of 100 between -10000 and 10000 and apply to
cut-and-project. Invalid, duplicate and unknown parameters
return a JSON error.

Requests are limited to approximately 10 per minute per client per Cloudflare
location. Successful responses are cached for one hour. Wallpapers use the
default animation position.

## Inspection

```bash
npm run --silent inspect -- --tiling square --width 320 --height 240 --tile-size 40
curl --fail 'http://localhost:8787/inspect?tiling=square&width=320&height=240&tileSize=40'
```

The CLI, site and Worker share the inspection implementation. The Worker
endpoint accepts `tiling`, `width`, `height`, `tileSize` and the pattern
parameters listed above. Width and height must be 10–500 world units; requests
exceeding the geometry budget are rejected. The Worker supplies a strict
100,000-cell cap to periodic generators; the browser currently supplies a
500,000-cell cap. These host-specific limits can change independently.

The JSON report describes a bounded patch using coordinate tolerances, sampled
coverage checks, and deterministic topology checks.
`coverage.nearEdgeSampleCount` reports how many samples fell
within the edge tolerance; those samples are still classified as gaps or
overlaps and are not discarded. `summary.deterministic` and
`diagnostics.deterministic` contain clustered-vertex separation, oriented-edge
matching, T-junction, clipped-area residual, Euler characteristic, component,
and hole measurements. Area and topology use triangle faces clipped to the
inspection core, so clipping can preserve disconnected parts of concave tiles.
Component counts include regions connected at a shared vertex.

`diagnostics.status` is `issues-detected` when any invariant or sampled check
fails, `no-issues-detected` when the requested sample budget and interior
topology checks are available and all checks pass, and `inconclusive` when the
finite patch has too few interior vertices to support those checks. A clean
status remains diagnostic evidence, not a proof of an infinite tiling.

The selectable Ammann-Beenker `multigrid` construction uses a conservative
Float ambiguity guard. It can refuse small viewports near world-coordinate
magnitude `1e9` even where the default `cut-and-project` construction succeeds.
Refusals are explicit generator-limit errors, not automatic backend changes.
