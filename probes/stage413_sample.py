# Cheap triage sample: for the fuel-24 unknown pairs at <= N leaves, classify by INF_8 first (cheap-ish), and for the
# INF_8-equal survivors try a BFS joinability search bounded by leaf count B. Reports only; per-pair time printed.
import sys, itertools, time
from multiprocessing import Pool
from stage412_conv_probe import S, terms, spine, show, reducts
import stage413_inf as I
def inf4(t): return (t, I.INF(t, 4))
def unknown_pairs(args):
    key, ts = args
    return [(t, u) for t, u in itertools.combinations(ts, 2) if I.conv(t, u, 24) is None]
def classify(pair):
    t, u = pair
    t0 = time.time()
    if I.INF(t, 8, 240) != I.INF(u, 8, 240): return ('inf8-differs', t, u, time.time() - t0)
    for B in (30, 40, 50):
        if reducts(t, B) & reducts(u, B): return (f'bfs-joined@{B}', t, u, time.time() - t0)
    return ('open', t, u, time.time() - t0)
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2])
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    with Pool(W) as p:
        divs = [t for t, n in zip(allt, p.map(I.nf, allt, chunksize=200)) if n is None]
        classes = {}
        for t, key in p.imap_unordered(inf4, divs, chunksize=20): classes.setdefault(key, []).append(t)
        jobs = [(k, v) for k, v in classes.items() if len(v) >= 2]
        unk = [pr for out in p.imap_unordered(unknown_pairs, jobs) for pr in out]
        print(f"<= {N}: {len(unk)} unknown pairs", flush=True)
        stats = {}
        for tag, t, u, dt in p.imap_unordered(classify, unk, chunksize=1):
            stats[tag] = stats.get(tag, 0) + 1
            if tag == 'open': print(f"  OPEN ({dt:.0f}s): {show(t)}  ~?  {show(u)}", flush=True)
    print("sample triage:", stats)
