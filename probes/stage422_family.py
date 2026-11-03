# Stage 422: why do the 40 twelve-leaf terms containing `S (S (S S)) S` blow the per-task node budget in the
# lazy-periodic verifier? Look at one: item sizes, item kinds (nf / hnf / no-hnf), and hnf argument counts, under a
# guarded single worker with a raised node budget.
import os, sys, time
os.environ.setdefault('HC_NODE_BUDGET', '150000000')
from poolguard import Pool
import stage416_hc as H
from stage417_decreasing import parse
def look(s):
    H.reset(); t = parse(s); out = [f"{s}:"]
    try:
        items = H.permanent_items(t, 300); out.append(f"  {len(items)} items, sizes {[H.LV[c] for c in items][:30]}")
        kinds = []
        for c in items[:12]:
            n = H.nf(c)
            if n is not None: kinds.append(('N', H.LV[n])); continue
            h = H.hnf(c)
            if h is not None: kinds.append(('H', len(H.spine(h)), H.LV[h])); continue
            kinds.append(('L', len(H.permanent_items(c, 60))))
        out.append(f"  kinds of first items (N size | H args size | L items): {kinds}")
        out.append(f"  scratch nodes used: {len(H.L) - H.BASE[0]:,}")
    except H.BudgetExceeded as e: out.append(f"  BUDGET {e} after {len(H.L) - H.BASE[0]:,} nodes")
    return "\n".join(out)
if __name__ == '__main__':
    terms = ["S S S (S (S (S S)) S) S S", "S (S S) (S (S (S S))) S S S", "S S S (S (S (S S)) S) S (S S)"]
    with Pool(1, initializer=H.init, initargs=(12,), mem_cap=6 * 2**30) as p:
        for r in p.imap_unordered(look, terms): print(r, flush=True)
