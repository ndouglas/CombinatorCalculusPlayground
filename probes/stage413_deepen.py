# Iterative deepening on one pair: INF at depth d = 4,5,6,7 (horizon 120), report first depth where they differ and
# how long each level took; then conv at fuel 24 depth d.
import sys, time
from stage413_pair import parse
import stage413_inf as I
t = parse(sys.argv[1]); u = parse(sys.argv[2])
for d in range(4, 8):
    t0 = time.time()
    a, b = I.INF(t, d, 120), I.INF(u, d, 120)
    print(f"depth {d}: INF equal = {a == b}  ({time.time()-t0:.1f}s)", flush=True)
    if a != b:
        # locate the first differing position
        def diff(x, y, path=""):
            if x == y: return None
            if isinstance(x, tuple) and isinstance(y, tuple) and x[0] == y[0] and len(x) == len(y):
                for i, (p, q) in enumerate(zip(x[1:], y[1:])):
                    r = diff(p, q, path + f".{i}")
                    if r: return r
            return (path, str(x)[:80], str(y)[:80])
        print("   first difference at", diff(a, b))
        break
t0 = time.time(); print("conv fuel 24 depth 8:", I.conv(t, u, 24, 8), f"({time.time()-t0:.1f}s)")
