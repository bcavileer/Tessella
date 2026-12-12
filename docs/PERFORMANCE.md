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

## Experimental periodic WGSL

Build the experimental assets for all ten periodic tilings with
`npm run build:wgsl`, then run
`npm run bench:periodic-wgsl`. The harness uses the original 257,049-candidate
flat-hex bounds, a 1280×720 desktop Chromium viewport and two measured warm
runs per case. It compares Wasm generation and packing into WebGL2 against the
Lean-emitted WebGPU path, including renderer initialization, submission and
GPU completion. RSS is sampled every 20 ms across the Chromium processes
reported at startup; it can miss peaks and double-count shared pages.

On headless Chromium SwiftShader restricted to two CPU cores, the measured
Wasm/WebGL2 runs took 508–520 ms without grid and 561–610 ms with grid;
generation took 294–356 ms and packing 91–101 ms / 181–195 ms respectively.
Sampled peak RSS was about 0.98 GiB. Lean WGSL/WebGPU took 503–513 ms without
grid and 1,839–1,894 ms with grid, with under 1 ms host window preparation,
no geometry packing and about 0.64 GiB sampled peak RSS. The shader prepared
the same 257,049-cell coverage but drew 47,089 / 47,961 visible-window cells.

These measurements cover the specialized hexagonal path only; they do not
establish performance for the generalized periodic renderer. They are paired
software-renderer measurements, not hardware GPU results or
presentation latency. The earlier unrestricted baseline was approximately
325–376 ms backend, 132–151 ms packing and 0.93 GiB sampled RSS; its harness
and resource limits differ. The experimental grid is slower in this
SwiftShader measurement despite lower host allocation.
