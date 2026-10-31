# Stage 416: SELF-EMBEDDING. Does any S-term t reduce to a term that contains a reduct of t as a PROPER subterm
# (t ->* C[t'] with t ->* t', C nonempty)?  Self-prefixing (X ~ X a, the descent cycle) and the fixed-point-like
# equation p ~ S p q both need it (notes §9). Bounded BFS over reducts of leaf count <= |t| + E.
import sys, time, functools
from multiprocessing import Pool
from stage412_conv_probe import S, terms, show, one_steps
@functools.lru_cache(maxsize=None)
def leaves(t):
    return 1 if t == S else leaves(t[0]) + leaves(t[1])
def reducts(t, B):
    seen = {t}; frontier = [t]
    while frontier:
        nxt = []
        for u in frontier:
            for v in one_steps(u):
                if leaves(v) <= B and v not in seen:
                    seen.add(v); nxt.append(v)
        frontier = nxt
    return seen
def subterms(t, acc):
    if t == S: return
    a, b = t
    acc.add(a); acc.add(b); subterms(a, acc); subterms(b, acc)
E = int(sys.argv[3]) if len(sys.argv) > 3 else 8
def check(t):
    R = reducts(t, leaves(t) + E)
    hits = []
    for u in R:
        subs = set(); subterms(u, subs)
        for s in subs & R:
            hits.append((u, s))
    return (t, len(R), hits)
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2])
    t0 = time.time()
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    nhit = 0; tot = 0; ex = []
    with Pool(W) as p:
        for t, nr, hits in p.imap_unordered(check, allt, chunksize=20):
            tot += nr
            if hits:
                nhit += 1
                if len(ex) < 20: ex.append((show(t), [(show(u), show(s)) for u, s in hits[:3]]))
    print(f"<= {N} leaves, reducts bounded by |t|+{E}: {len(allt)} terms, {tot} reducts explored, SELF-EMBEDDING terms: {nhit} ({time.time()-t0:.0f}s)")
    for e in ex: print("  ", e)
