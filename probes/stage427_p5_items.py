# Stage 427: print the early permanent items of the period-5 stream (sizes, normal-form status, rendered prefixes).
import os, sys
os.environ.setdefault('HC_NODE_BUDGET', '100000000')
import stage416_hc as H
from stage417_decreasing import parse
N = int(sys.argv[1]); s = sys.argv[2]; K = int(sys.argv[3]) if len(sys.argv) > 3 else 400
M = int(sys.argv[4]) if len(sys.argv) > 4 else 46
for k in range(1, N + 1): H.terms(k)
H.freeze(); H.NF_STEPS = 20000; H.NF_SIZE = 4000
H.reset(); t = parse(s); items = H.permanent_items(t, K)
print(f"{s}: {len(items)} items at K={K}", flush=True)
for i, c in enumerate(items[:M]):
    n = H.nf(c)
    print(f"item {i:3d} size {H.LV[c]:5d} nf {'yes size ' + str(H.LV[n]) if n is not None else 'none'}: {H.show(c)[:160]}", flush=True)
