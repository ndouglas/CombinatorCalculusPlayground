# Consistency check of the necessity theorem: every pair the search REFUTES (proved non-convertible) must have
# DIFFERENT infinitary normal forms. Recompute INF_4 classes at <= N leaves, collect refuted pairs, run lazy_compare.
import sys, itertools, time
from multiprocessing import Pool
from stage412_conv_probe import terms, show
import stage413_inf as I
from stage413_lazy import lazy_compare
def inf4(t): return (t, I.INF(t, 4))
def refuted(args):
    key, ts = args
    return [(t, u) for t, u in itertools.combinations(ts, 2) if I.conv(t, u, 24) is False]
def check(pair):
    t, u = pair
    return (lazy_compare(t, u, 600), t, u)
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2]); t0 = time.time()
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    with Pool(W) as p:
        divs = [t for t, n in zip(allt, p.map(I.nf, allt, chunksize=200)) if n is None]
        classes = {}
        for t, key in p.imap_unordered(inf4, divs, chunksize=20): classes.setdefault(key, []).append(t)
        jobs = [(k, v) for k, v in classes.items() if len(v) >= 2]
        ref = [pr for out in p.imap_unordered(refuted, jobs) for pr in out]
        print(f"<= {N}: {len(ref)} refuted pairs ({time.time()-t0:.0f}s)", flush=True)
        stats = {}
        for r, t, u in p.imap_unordered(check, ref):
            k = r[0]; stats[k] = stats.get(k, 0) + 1
            if k == 'agree': print(f"  INCONSISTENT (refuted but INF agree on {r[1]} nodes): {show(t)}  ~?  {show(u)}", flush=True)
    print("refuted-vs-INF check:", stats, f"({time.time()-t0:.0f}s)")
