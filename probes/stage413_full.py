# Stage 413: the full C3 test at leaf count N (parallel): INF_4 classes of divergent terms, fuel-24 convertibility
# search within classes, then triage of unknowns (INF_8 with horizon 240; fuel 48 depth 10); PERSISTENT pairs printed.
import sys, itertools, time
from multiprocessing import Pool
from stage412_conv_probe import S, terms, spine, show
import stage413_inf as I
import signal
from stage413_lazy import lazy_compare
from stage412_conv_probe import reducts, leaves
class TO(Exception): pass
def _alarm(signum, frame): raise TO()
def inf4(t): return (t, I.INF(t, 4))
def work(args):
    key, ts = args
    out = {'joined': 0, 'refuted': 0, 'joined-deeper': 0, 'refuted-deep': 0, 'PERSISTENT': 0, 'pers': []}
    for t, u in itertools.combinations(ts, 2):
        r = I.conv(t, u, 24)
        if r is True: out['joined'] += 1; continue
        if r is False:
            # consistency check of the necessity theorem: a refuted pair must have different INFs
            signal.signal(signal.SIGALRM, _alarm)
            try:
                signal.alarm(240)
                lc = lazy_compare(t, u, 600)
                signal.alarm(0)
                if lc[0] == 'differs': out['refuted'] += 1
                else:
                    out['refuted-INCONSISTENT'] = out.get('refuted-INCONSISTENT', 0) + 1
                    out['pers'].append((show(t), show(u), f"REFUTED but INF agree on {lc[1]} nodes"))
            except TO:
                out['refuted-timeout'] = out.get('refuted-timeout', 0) + 1
            continue
        signal.signal(signal.SIGALRM, _alarm)
        try:
            signal.alarm(240)
            lc = lazy_compare(t, u, 600)
            if lc[0] == 'differs': out['inf-differs'] = out.get('inf-differs', 0) + 1; signal.alarm(0); continue
            r = I.conv(t, u, 32, 8)
            signal.alarm(0)
        except TO:
            out['timeout'] = out.get('timeout', 0) + 1; continue
        if r is True: out['joined-deeper'] += 1
        elif r is False: out['refuted-deep'] += 1
        else:
            # third stage: bounded BFS joinability (head-normalising first can hide a one-step internal join)
            joined = False
            try:
                signal.alarm(240)
                for B in range(max(leaves(t), leaves(u)) + 4, 61, 4):
                    if reducts(t, B) & reducts(u, B): joined = True; break
                signal.alarm(0)
            except TO:
                pass
            if joined: out['joined-bfs'] = out.get('joined-bfs', 0) + 1
            else:
                out['PERSISTENT'] += 1
                out['pers'].append((show(t), show(u), lc[1]))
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
    for a, b, n in pers: print(f"  PERSISTENT ({n}):", a, " ~? ", b)
