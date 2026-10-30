# How do INF-equal no-hnf pairs join? Report (k, l) and whether one is a head-reduct-then-internal-reduct of the other.
import sys, itertools
from stage412_conv_probe import S, terms, spine, head_step, show, leaves
from stage413_inf import nf, hnf, head_items, INF, conv
N = int(sys.argv[1]) if len(sys.argv) > 1 else 9
allt = [t for n in range(1, N + 1) for t in terms(n)]
nohnf = [t for t in allt if nf(t) is None and hnf(t) is None]
classes = {}
for t in nohnf: classes.setdefault(INF(t, 4), []).append(t)
shown = 0
for key, ts in classes.items():
    if len(ts) < 2: continue
    for t, u in itertools.combinations(ts, 2):
        T = head_items(t, 24); U = head_items(u, 24)
        found = None
        for k, tk in enumerate(T):
            for l, ul in enumerate(U):
                a, b = spine(tk), spine(ul)
                if len(a) == len(b) and all(conv(x, y, 12, 5) is True for x, y in zip(a, b)):
                    found = (k, l, [x == y for x, y in zip(a, b)]); break
            if found: break
        print(f"{show(t)}  ~  {show(u)}   first sync (k,l)={found[:2] if found else None} items literally equal: {found[2] if found else '-'}")
        shown += 1
        if shown >= 25: sys.exit()
