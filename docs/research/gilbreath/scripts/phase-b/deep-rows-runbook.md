# Runbook: deep-row scan of the prime half-gap triangle to 10¹¹

A self-contained job for one Linux machine. It extends the Phase B measurements
([note 15](../../15-phase-b-obstruction-blocks.md)) from 512 rows to 4,096 rows over the primes
below 10¹¹. Nothing here needs judgement beyond the checks listed; if a check fails, stop and
report.

## What it computes

Take the odd primes 3, 5, 7, … below X and the halved gaps a_n = (p_{n+1} − p_n)/2 as row 0.
Row i + 1 is |row_i[j] − row_i[j+1]|. Over rows 0 to R − 1, the program `blocks` records for
each row its maximum, its longest run of zeros and its longest {0, d} stretch per dyadic class
of d, and at each checkpoint X_c some prefix statistics. The question is whether the longest
zero run grows with depth or only with the width of the range. Below 10¹⁰ with 4,096 rows it
is 38, and it reached 43 below 10¹² in the first 512 rows.

## Requirements

- Linux on x86-64, `gcc` with OpenMP (`-fopenmp`), `sha256sum`, `awk`, `diff`.
- At least 8 GB of RAM (expected peak about 3 GB: the half-gaps are streamed in blocks of
  10⁹, 2 GB each).
- Under 10 MB of disk for the outputs.
- Many cores. The work is 4.1 × 10⁹ half-gaps × 4,096 rows ≈ 1.7 × 10¹³ cell updates, about
  47 core-hours at the rate measured on the reference machine (about 10⁸ cells per second per
  thread): about 2.5 hours on 20 threads, 6 hours on 8.

## Inputs

From the repository `bcavileer/tessella`, branch `claude/project-thread-3dwq7z`, commit
`3abf1b8` or later:

- `docs/research/gilbreath/scripts/phase-b/blocks.c`, the program. Its SHA-256 at that commit
  is `0777096f003b14588515f8f02a136995144f374dd136df4bdfdf579c46373931`.
- `docs/research/gilbreath/scripts/phase-b/data/blocks-4e9-r2048.txt`, reference for the pilot.
- `docs/research/gilbreath/scripts/phase-b/data/blocks-1e11.txt`, reference for the full run
  (the same range with 512 rows).

Do not modify `blocks.c`.

## Steps

Run everything from `docs/research/gilbreath/scripts/phase-b/`.

### 1. Build and check the source

```bash
sha256sum blocks.c     # must print 0777096f003b1458...46373931
gcc -O3 -march=native -fopenmp blocks.c -o blocks -lm
export OMP_NUM_THREADS=$(nproc)    # or fewer, to leave cores free
```

### 2. Define the comparison filter

Positions of maxima can legitimately differ between runs when two stretches tie in length
(which one is kept depends on how the work is split across threads). The filter keeps every
value and drops the column fields.

```bash
strip() {
  awk '$1=="CP"  { print $1, $2, $3, $4, $5, $6, $7, $9; next }
       $1=="N"   { print; next }
       $1=="ROW" { s = $1 " " $2 " " $3 " " $5
                   for (c = 0; c < 11; c++) s = s " " $(7 + 3*c) " " $(8 + 3*c)
                   print s }' "$1"
}
```

A `ROW` line is `ROW row rowMax rowMaxCol zeroMax zeroMaxCol`, then for each of the 11 classes
`blk d col`. A `CP` line is `CP X s H_s B_s B_row B_d B_col D_s`. `N` lines are window counts.

### 3. Pilot (about 4 minutes on 20 threads)

```bash
start=$(date +%s)
./blocks 4000000000 2048 16384 1000000000 2000000000 4000000000 \
  > pilot-4e9-r2048.txt 2> pilot-4e9-r2048.log
echo "pilot wall time: $(( $(date +%s) - start )) s"
diff <(strip pilot-4e9-r2048.txt) <(strip data/blocks-4e9-r2048.txt) && echo PILOT OK
```

**Check:** `PILOT OK` must print. The pilot is 3.9 × 10¹¹ cell updates. Use its wall time to
estimate the full run: full time ≈ pilot time × 43. If that is far beyond what you can afford,
stop and report the pilot time instead.

### 4. Full run

Use exactly these checkpoints, the same as the 512-row reference, so its output can be
compared line for line:

```bash
start=$(date +%s)
./blocks 100000000000 4096 16384 10000000 31622777 100000000 316227766 \
  1000000000 2000000000 3162277660 10000000000 31622776602 100000000000 \
  > blocks-1e11-r4096.txt 2> blocks-1e11-r4096.log
echo "full wall time: $(( $(date +%s) - start )) s"
```

The log prints one line per superblock (5 in all) with elapsed seconds, so progress can be
followed with `tail -f blocks-1e11-r4096.log`. The program does not checkpoint: if it is
interrupted, rerun step 4 from the start.

### 5. Validate the full run

```bash
grep -c '^ROW' blocks-1e11-r4096.txt                    # must be 4096
head -1 blocks-1e11-r4096.txt                           # must show half-gaps=4118054811
diff <(strip blocks-1e11-r4096.txt | grep -v '^ROW') \
     <(strip data/blocks-1e11.txt  | grep -v '^ROW') && echo CHECKPOINTS OK
diff <(strip blocks-1e11-r4096.txt | awk '$1=="ROW" && $2 < 512') \
     <(strip data/blocks-1e11.txt  | awk '$1=="ROW"') && echo ROWS 0-511 OK
```

**Checks:** 4,096 rows; 4,118,054,811 half-gaps; `CHECKPOINTS OK` (the last checkpoint line
must read `CP 100000000000 4118054811 232 32 21 3 … 416` before stripping); `ROWS 0-511 OK`.

### 6. Summarize

```bash
F=blocks-1e11-r4096.txt
for lo in 0 512 1024 2048; do
  awk -v lo=$lo '$1=="ROW" && $2>=lo { if ($5>m) { m=$5; r=$2 } }
                 END { print "rows >= " lo ": longest zero run " m " at row " r }' $F
done
awk '$1=="ROW" && $2>=2048 { s+=$5; n++ } END { print "mean of per-row longest zero run, rows 2048-4095: " s/n }' $F
awk '$1=="ROW" && $3<=1 { print "first row with all entries <= 1: " $2; exit }' $F
awk '$1=="ROW" { print $5 }' $F | sort -n | uniq -c | tail -5
```

## What to hand back

Do not commit or push anything. Return:

1. `blocks-1e11-r4096.txt` and `blocks-1e11-r4096.log` (and the pilot's two files).
2. The outputs of the checks in steps 1, 3 and 5, including `PILOT OK`, `CHECKPOINTS OK` and
   `ROWS 0-511 OK`, or the exact diff if one failed.
3. The summary from step 6.
4. The machine: CPU model (`lscpu | grep 'Model name'`), thread count used, RAM, and both wall
   times.

## Reference values

| Range | Rows | Longest zero run (row) | Collapse row | Source |
| --- | --- | --- | --- | --- |
| below 10⁹ | 4,096 | 35 (300, 723) | 247 | `data/blocks-1e9-r4096.txt` |
| below 4 × 10⁹ | 2,048 | 36 (51, 1,476) | 322 | `data/blocks-4e9-r2048.txt` |
| below 10¹⁰ | 4,096 | 38 (1,394; 3,333 for rows ≥ 2,048) | 328 | `data/blocks-1e10-r4096.txt` |
| below 10¹¹ | 512 | 37 (161, 384, 404, 443) | 416 | `data/blocks-1e11.txt` |
| below 10¹² | 512 | 43 (511) | 480 | `data/blocks-1e12.txt` |
