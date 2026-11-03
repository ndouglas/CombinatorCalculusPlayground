# Stage 423: try to JOIN c_i with c_{i+p} (bounded BFS over reducts) for the survivors in a verify-format file.
# Theorem C: an engine recurrence of period p from j makes every later pair convertible; a join is positive evidence,
# exhaustion at the bound is not a refutation.
import os, sys, re, time
os.environ.setdefault('HC_NODE_BUDGET', '300000000')
from poolguard import Pool
import stage416_hc as H
from stage417_decreasing import parse
IN = sys.argv[1]; N = int(sys.argv[2]); W = int(sys.argv[3]); B = int(sys.argv[4]); PAIRS = int(sys.argv[5]) if len(sys.argv) > 5 else 3
def init(n):
    for k in range(1, n + 1): H.terms(k)
    H.freeze()
def job(args):
    s_str, st, p, i = args
    try:
        H.reset(); t = parse(s_str); items = H.permanent_items(t, 400)
        a, b = items[i], items[i + p]; t0 = time.time()
        r = H.joinable_bfs(a, b, max(H.LV[a], H.LV[b]) + B)
        return (s_str, i, p, H.LV[a], H.LV[b], 'JOINED' if r else 'no join', f"{time.time()-t0:.0f}s, {len(H.L)-H.BASE[0]:,} nodes")
    except H.BudgetExceeded as e: return (s_str, i, p, 0, 0, 'BUDGET', str(e))
if __name__ == '__main__':
    jobs = []
    for line in open(IN):
        m = re.match(r"SURVIVOR (.+?): \d+ items, lazy-periodic \[\((\d+), (\d+)\)", line)
        if m:
            s_str, st, p = m.group(1), int(m.group(2)), int(m.group(3))
            jobs += [(s_str, st + k, p, st + k) for k in range(PAIRS)]
    jobs = [(s, st, p, i) for s, st, p, i in jobs]
    print(f"{len(jobs)} join attempts at bound +{B}", flush=True)
    with Pool(W, initializer=init, initargs=(N,)) as pl:
        for s_str, i, p, la, lb, tag, info in pl.imap_unordered(job, jobs, chunksize=1):
            print(f"{tag} {s_str} ({i}, {i+p}) sizes {la}/{lb}: {info}", flush=True)
    print("done", flush=True)
