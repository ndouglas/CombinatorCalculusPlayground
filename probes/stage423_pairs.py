# Stage 423: lazy INF comparison of explicitly listed item pairs (i, i+p) at a large budget, under poolguard.
# Args: N W K BUD, then jobs "term|i|p" ... (term in show() syntax).
import os, sys, time
os.environ.setdefault('HC_NODE_BUDGET', '400000000')
from poolguard import Pool
import stage416_hc as H
from stage417_decreasing import parse
N = int(sys.argv[1]); W = int(sys.argv[2]); K = int(sys.argv[3]); BUD = int(sys.argv[4])
def init(n):
    for k in range(1, n + 1): H.terms(k)
    H.freeze()
def job(spec):
    s, i, p = spec.split('|'); i = int(i); p = int(p)
    try:
        H.reset(); t = parse(s); items = H.permanent_items(t, K); t0 = time.time()
        r = H.lazy_compare(items[i], items[i + p], BUD)
        return (s, i, p, H.LV[items[i]], H.LV[items[i + p]], r, f"{time.time()-t0:.0f}s")
    except H.BudgetExceeded as e: return (s, i, p, 0, 0, ('BUDGET', str(e)), '')
if __name__ == '__main__':
    jobs = sys.argv[5:]
    print(f"{len(jobs)} pairs, K={K}, budget {BUD}", flush=True)
    with Pool(W, initializer=init, initargs=(N,)) as pl:
        for s, i, p, la, lb, r, dt in pl.imap_unordered(job, jobs, chunksize=1):
            print(f"{'SEPARATED' if r[0] == 'differs' else r[0].upper()} {s} ({i}, {i+p}) sizes {la}/{lb}: {r} {dt}", flush=True)
    print("done", flush=True)
