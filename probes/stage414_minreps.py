# Stage 414: DESCENT-READINESS OF MINIMAL REPRESENTATIVES.
# If every ~-class of divergent S-terms has a minimal-size member that is "descent-ready" —
#   spine-type (head-divergent): its last argument is PERMANENT (the head sequence never returns to spine length 3,
#       i.e. the term without its last argument is itself head-divergent),
#   hnf-type: the member IS a head normal form (spine <= 2),
# then C30 follows by induction on the sum of minimal representative sizes (see docs/rta97-notes.md §6).
# This probe tests that property on INF_4 classes of divergent terms with <= N leaves.
import sys, itertools, time
from multiprocessing import Pool
from stage412_conv_probe import S, terms, spine, show, leaves, head_step
import stage413_inf as I
from stage413_lazy import lazy_compare
def inf4(t): return (t, I.INF(t, 4))
def no_root_step(t, K=400):
    """head sequence never reaches spine length 3 within K steps (=> last argument permanent, heuristically)"""
    u = t
    for _ in range(K):
        if len(spine(u)) == 3: return False
        u = head_step(u)
        if u is None: return False
    return True
def ready(t):
    if I.hnf(t) is None: return no_root_step(t)
    return len(spine(t)) <= 2
def analyse(args):
    key, ts = args
    m = min(leaves(t) for t in ts)
    mins = [t for t in ts if leaves(t) == m]
    kind = 'spine' if key[0] == 'L' else ('hnf' if key[0] == 'H' else 'nf')
    rd = [t for t in mins if ready(t)]
    return (kind, len(ts), len(mins), len(rd), mins[:3], ts)
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2])
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    with Pool(W) as p:
        divs = [t for t, n in zip(allt, p.map(I.nf, allt, chunksize=200)) if n is None]
        classes = {}
        for t, key in p.imap_unordered(inf4, divs, chunksize=20): classes.setdefault(key, []).append(t)
        res = list(p.imap_unordered(analyse, list(classes.items()), chunksize=4))
    stats = {}
    bad = []
    for kind, n, nm, nr, mins, ts in res:
        k = (kind, 'some-min-ready' if nr > 0 else 'NO-min-ready')
        stats[k] = stats.get(k, 0) + 1
        if nr == 0: bad.append((kind, n, mins, ts))
    print(f"<= {N}: {len(classes)} INF_4 classes of divergent terms; {sorted(stats.items())}")
    for kind, n, mins, ts in bad[:25]:
        print(f"  NO ready minimal member ({kind}, class size {n}): " + " | ".join(show(t) for t in mins))
