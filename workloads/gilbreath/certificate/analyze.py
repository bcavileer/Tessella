import json, sys, numpy as np, math
from pathlib import Path
D = Path(sys.argv[1])
output = Path(sys.argv[2]) if len(sys.argv) > 2 else Path("result.json")
base, target, q, shift, tiers = 6_155_058_500_885_864, 95_676_260_903_887_605, 2**43, 114, 736
step = q-64
blocks = (target-base+step-1)//step
first, last = shift-tiers, blocks-1
C = last-first+1
words = np.empty((C, blocks), dtype=np.uint64)
for i,a in enumerate(range(first, last+1)):
    with open(D/f'center-{a}.shard','rb') as f:
        f.readline(16384)
        words[i] = np.frombuffer(f.read(8*blocks), dtype='<u8')
last_n = tiers+last-shift
inputs = np.zeros((last_n+1, blocks), dtype=np.uint64)
for m in range(last_n+1):
    l = np.arange(max(0, m+first), blocks)
    inputs[m, l] = words[l-m-first, l]
# Lucas / subset-sum XOR transform over n
T = inputs
s = 1
while s <= last_n:
    for st in range(s, last_n+1, 2*s):
        w = min(s, last_n+1-st)
        T[st:st+w] ^= T[st-s:st-s+w]
    s *= 2
# popcount and longest zero run, vectorised via byte tables
pc8 = np.array([bin(i).count('1') for i in range(256)], dtype=np.uint8)
def popcount(x):
    b = x.view(np.uint8).reshape(-1,8)
    return pc8[b].sum(1)
def longest_zero_run(x):
    x = x.copy(); best = np.zeros(x.shape, np.uint8)
    z = ~x  # ones where cell even
    run = np.zeros(x.shape, np.uint8)
    for k in range(64):
        bit = (z >> np.uint64(k)) & np.uint64(1)
        run = np.where(bit==1, run+1, 0).astype(np.uint8)
        best = np.maximum(best, run)
    return best
W = np.zeros(65, np.int64); R = np.zeros(65, np.int64)
byband = {}
checked = 0
for n in range(1, last_n+1):
    a0 = max(0, n+shift-tiers); a1 = min(blocks, n+shift)
    if a0 >= a1: continue
    v = T[n, a0:a1]
    if (v==0).any(): print('EMPTY', n)
    w = popcount(v); r = longest_zero_run(v)
    W += np.bincount(w, minlength=65); R += np.bincount(r, minlength=65)
    band = int(math.log2(n))
    bw = byband.setdefault(band, [0,0.0,99,0])
    bw[0] += len(v); bw[1] += float(w.sum()); bw[2] = min(bw[2], int(w.min())); bw[3] = max(bw[3], int(r.max()))
    checked += len(v)
# baseline: row-0 words (64 consecutive primes' residues), all words in shards
w0 = popcount(words.ravel()); r0 = longest_zero_run(words.ravel())
out = dict(checked=checked, weight_hist=W.tolist(), zero_run_hist=R.tolist(),
           byband={k:dict(windows=v[0], mean_weight=v[1]/v[0], min_weight=v[2], max_zero_run=v[3]) for k,v in sorted(byband.items())},
           row0_weight_hist=np.bincount(w0,minlength=65).tolist(), row0_zero_run_hist=np.bincount(r0,minlength=65).tolist())
output.write_text(json.dumps(out), encoding="utf-8")
print(checked)
