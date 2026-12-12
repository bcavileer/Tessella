# Performance

In the development server, open **Diagnostics** and select **Start capture**.
Stop it manually or wait for the 60-second limit. Reports are saved under
`tmp/performance-reports/`; **Download report** provides an alternative.
**Capture next startup** begins before React mounts, not at navigation.

Open `/?bench=1` in the development server for the benchmark; results are saved
under `tmp/bench-results/`. Compare the same scene, viewport, device-pixel
ratio and animation phase. Measure generation, transfer, packing, drawing and
presentation separately where possible.

The experimental Penrose compute benchmark's CPU baseline is Lean/Wasm
subdivision, merging, Float export, copying and half-tile record counting; GPU
compute timings do not include the same merge and export work.
