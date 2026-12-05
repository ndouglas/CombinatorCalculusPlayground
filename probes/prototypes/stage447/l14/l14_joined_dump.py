# L14 (lefford): dump the <= N-leaf pairs that the Stage 413 search REFUTES (conv fuel 24 returns False) inside INF_4 classes.
import sys, itertools, time
sys.path.insert(0, '/home/' + __import__('getpass').getuser() + '/ccp/probes')
from poolguard import Pool
from stage412_conv_probe import terms, show
import stage413_inf as I
def inf4(t): return (t, I.INF(t, 4))
def refuted(args):
    key, ts = args
    return [(t, u) for t, u in itertools.combinations(ts, 2) if t != u and I.conv(t, u, 24) is True]
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2]); t0 = time.time()
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    with Pool(W) as p:
        divs = [t for t, n in zip(allt, p.map(I.nf, allt, chunksize=200)) if n is None]
        classes = {}
        for t, key in p.imap_unordered(inf4, divs, chunksize=20): classes.setdefault(key, []).append(t)
        jobs = [(k, v) for k, v in classes.items() if len(v) >= 2]
        print(f"# classes {len(classes)} multi {len(jobs)} ({time.time()-t0:.0f}s)", flush=True)
        n = 0
        for out in p.imap_unordered(refuted, jobs):
            for t, u in out:
                print(show(t), '|', show(u), flush=True); n += 1
    print(f"# {n} joined pairs ({time.time()-t0:.0f}s)")
