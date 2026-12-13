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
`phasonY`. Ammann–Beenker defaults to `cut-and-project`;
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

The versioned JSON report describes a bounded patch using coordinate tolerances
and sampled coverage checks.
