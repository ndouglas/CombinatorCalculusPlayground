# How do INF-equal no-hnf pairs synchronise? Distribution of the first (k, l) with equal spine lengths and pairwise
# convertible items, and examples where both k, l >= 1 and the items are not literally equal (the non-trivial regime).
import sys, itertools, time
from multiprocessing import Pool
from stage412_conv_probe import S, terms, spine, show
import stage413_inf as I
def inf4(t): return (t, I.INF(t, 4))
def first_sync(pair):
    t, u = pair
    T = I.head_items(t, 24); U = I.head_items(u, 24)
    for s in range(0, 49):                       # by increasing k + l
        for k in range(0, s + 1):
            l = s - k
            if k > 24 or l > 24: continue
            a, b = spine(T[k]), spine(U[l])
            if len(a) != len(b): continue
            rs = [I.conv(x, y, 12, 5) for x, y in zip(a, b)]
            if all(r is True for r in rs):
                return (k, l, [x == y for x, y in zip(a, b)], t, u)
    return None
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2])
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    with Pool(W) as p:
        divs = [t for t, n in zip(allt, p.map(I.nf, allt, chunksize=200)) if n is None]
        nohnf = [t for t, h in zip(divs, p.map(I.hnf, divs, chunksize=50)) if h is None]
        classes = {}
        for t, key in p.imap_unordered(inf4, nohnf, chunksize=20): classes.setdefault(key, []).append(t)
        pairs = [pr for ts in classes.values() for pr in itertools.combinations(ts, 2)]
        print(f"<= {N}: no-hnf {len(nohnf)}, INF_4-equal no-hnf pairs {len(pairs)}", flush=True)
        dist = {}; ex = []; nosync = 0
        for r in p.imap_unordered(first_sync, pairs, chunksize=4):
            if r is None: nosync += 1; continue
            k, l, eq, t, u = r
            dist[(k, l, 'literal' if all(eq) else 'conv-items')] = dist.get((k, l, 'literal' if all(eq) else 'conv-items'), 0) + 1
            if not all(eq) and len(ex) < 12: ex.append((k, l, eq, t, u))
    print("first-sync distribution (k,l): count:", sorted(dist.items()))
    print("no sync within k,l <= 24:", nosync)
    for k, l, eq, t, u in ex: print(f"  ({k},{l}) literal={eq}: {show(t)}  ~  {show(u)}")
