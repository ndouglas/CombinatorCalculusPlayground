# Parallel driver: INF classes of divergent S-terms with <= N leaves; conv search within classes (multiprocessing).
import sys, itertools, time
from multiprocessing import Pool
from stage412_conv_probe import S, terms, spine, show
import stage413_inf as I
def inf_of(t): return (t, I.INF(t, D))
def work(args):
    key, ts = args
    out = {'joined': 0, 'refuted': 0, 'unknown': 0, 'ex': [], 'slow': []}
    for t, u in itertools.combinations(ts, 2):
        r = I.conv(t, u, FUEL)
        if r is True: out['joined'] += 1
        elif r is False: out['refuted'] += 1
        else:
            out['unknown'] += 1
            if len(out['ex']) < 5: out['ex'].append((show(t), show(u)))
    return out
if __name__ == '__main__':
    N = int(sys.argv[1]); D = int(sys.argv[2]); FUEL = int(sys.argv[3]); W = int(sys.argv[4])
    t0 = time.time()
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    with Pool(W) as p:
        divs = [t for t, n in zip(allt, p.map(I.nf, allt, chunksize=200)) if n is None]
        print(f"terms <= {N}: {len(allt)}; divergent {len(divs)}  ({time.time()-t0:.0f}s)", flush=True)
        nohnf = sum(1 for t in divs if I.hnf(t) is None)
        print(f"no-hnf: {nohnf}", flush=True)
        bad = [t for t in divs if I.hnf(t) is None and min(len(spine(u)) for u in I.head_items(t, 600)[300:]) < 8]
        print(f"no-hnf terms whose spine dips below 8 in head steps 300..600: {len(bad)} {[show(t) for t in bad[:5]]}", flush=True)
        classes = {}
        for t, key in p.imap_unordered(inf_of, divs, chunksize=20):
            classes.setdefault(key, []).append(t)
        sizes = sorted((len(v) for v in classes.values()), reverse=True)
        print(f"INF_{D} classes: {len(classes)}; largest {sizes[:12]}; singletons {sizes.count(1)}  ({time.time()-t0:.0f}s)", flush=True)
        jobs = [(k, v) for k, v in classes.items() if len(v) >= 2]
        tot = {'joined': 0, 'refuted': 0, 'unknown': 0}; ex = []
        for out in p.imap_unordered(work, jobs):
            for k in tot: tot[k] += out[k]
            ex += out['ex']
    print(f"INF-equal divergent pairs: {tot}  ({time.time()-t0:.0f}s)")
    for a, b in ex[:40]: print("   unknown:", a, " ~? ", b)
