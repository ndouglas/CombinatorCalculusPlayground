# Stage 413: LAZY breadth-first comparison of two infinitary normal forms, stopping at the first difference.
# Node kinds: ('N', nf) leaf | ('H', k) hnf with k argument children | ('L', m) no-hnf with its first m permanent items as
# children (m capped by ITEMS; the spine is infinite, so agreement is always "on the explored prefix").
# Returns ('differs', node_index, kind_t, kind_u) or ('agree', nodes_compared).
import sys, itertools, time, signal
from collections import deque
from multiprocessing import Pool
from stage412_conv_probe import S, terms, spine, show
import stage413_inf as I
ITEMS = 12; HORIZON = 120
def node(t):
    n = I.nf(t)
    if n is not None: return ('N', n), []
    h = I.hnf(t)
    if h is not None:
        a = spine(h); return ('H', len(a)), a
    items = I.permanent_items(t, HORIZON)[:ITEMS]
    return ('L', len(items)), items
def lazy_compare(t, u, budget):
    q = deque([(t, u)]); n = 0
    while q and n < budget:
        x, y = q.popleft(); n += 1
        if x == y: continue
        kx, cx = node(x); ky, cy = node(y)
        if kx != ky: return ('differs', n, kx if kx[0] != 'N' else ('N', show(kx[1])[:60]), ky if ky[0] != 'N' else ('N', show(ky[1])[:60]))
        q.extend(zip(cx, cy))
    return ('agree', n)
class TO(Exception): pass
def _alarm(signum, frame): raise TO()
def inf4(t): return (t, I.INF(t, 4))
def unknown_pairs(args):
    key, ts = args
    return [(t, u) for t, u in itertools.combinations(ts, 2) if I.conv(t, u, 24) is None]
def classify(pair):
    t, u = pair
    signal.signal(signal.SIGALRM, _alarm)
    t0 = time.time()
    try:
        signal.alarm(240)
        r = lazy_compare(t, u, 600)
        if r[0] == 'differs': tag = f'differs@{r[1]}'
        else:
            c = I.conv(t, u, 32, 8)
            tag = 'joined-deeper' if c is True else ('refuted-deeper' if c is False else f'OPEN(agree on {r[1]} nodes)')
        signal.alarm(0)
    except TO:
        tag = 'timeout'
    return (tag, t, u, time.time() - t0)
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2])
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    with Pool(W) as p:
        divs = [t for t, n in zip(allt, p.map(I.nf, allt, chunksize=200)) if n is None]
        classes = {}
        for t, key in p.imap_unordered(inf4, divs, chunksize=20): classes.setdefault(key, []).append(t)
        jobs = [(k, v) for k, v in classes.items() if len(v) >= 2]
        unk = [pr for out in p.imap_unordered(unknown_pairs, jobs) for pr in out]
        print(f"<= {N}: {len(unk)} unknown pairs at fuel 24", flush=True)
        stats = {}
        for tag, t, u, dt in p.imap_unordered(classify, unk, chunksize=1):
            key = tag.split('@')[0].split('(')[0]
            stats[key] = stats.get(key, 0) + 1
            if key in ('OPEN', 'timeout'): print(f"  {tag} ({dt:.0f}s): {show(t)}  ~?  {show(u)}", flush=True)
    print("lazy triage:", stats, flush=True)
