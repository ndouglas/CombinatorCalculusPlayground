# Stage 413: the full C3 test at leaf count N (parallel): INF_4 classes of divergent terms, fuel-24 convertibility
# search within classes, then triage of unknowns (INF_8 with horizon 240; fuel 48 depth 10); PERSISTENT pairs printed.
import sys, itertools, time
from multiprocessing import Pool
from stage412_conv_probe import S, terms, spine, show
import stage413_inf as I
def inf4(t): return (t, I.INF(t, 4))
def work(args):
    key, ts = args
    out = {'joined': 0, 'refuted': 0, 'inf8-differs': 0, 'joined-fuel48': 0, 'refuted-deep': 0, 'PERSISTENT': 0, 'pers': []}
    for t, u in itertools.combinations(ts, 2):
        r = I.conv(t, u, 24)
        if r is True: out['joined'] += 1; continue
        if r is False: out['refuted'] += 1; continue
        if I.INF(t, 8, 240) != I.INF(u, 8, 240): out['inf8-differs'] += 1; continue
        r = I.conv(t, u, 48, 10)
        if r is True: out['joined-fuel48'] += 1
        elif r is False: out['refuted-deep'] += 1
        else:
            out['PERSISTENT'] += 1
            if len(out['pers']) < 20: out['pers'].append((show(t), show(u)))
    return out
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2])
    EXACT = len(sys.argv) > 3 and sys.argv[3] == 'exact'   # only terms with exactly N leaves (pairs within that size)
    t0 = time.time()
    allt = terms(N) if EXACT else [t for n in range(1, N + 1) for t in terms(n)]
    with Pool(W) as p:
        divs = [t for t, n in zip(allt, p.map(I.nf, allt, chunksize=500)) if n is None]
        print(f"{'exactly' if EXACT else '<='} {N} leaves: {len(allt)} terms; divergent {len(divs)} ({time.time()-t0:.0f}s)", flush=True)
        classes = {}
        for t, key in p.imap_unordered(inf4, divs, chunksize=50): classes.setdefault(key, []).append(t)
        sizes = sorted((len(v) for v in classes.values()), reverse=True)
        print(f"INF_4 classes: {len(classes)}; largest {sizes[:10]}; singletons {sizes.count(1)} ({time.time()-t0:.0f}s)", flush=True)
        jobs = sorted([(k, v) for k, v in classes.items() if len(v) >= 2], key=lambda kv: -len(kv[1]))
        tot = {}; pers = []
        for out in p.imap_unordered(work, jobs):
            for k, v in out.items():
                if k == 'pers': pers += v
                else: tot[k] = tot.get(k, 0) + v
    print(f"RESULT {N}: {tot} ({time.time()-t0:.0f}s)")
    for a, b in pers[:100]: print("  PERSISTENT:", a, " ~? ", b)
