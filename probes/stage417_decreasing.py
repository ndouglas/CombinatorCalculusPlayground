# Stage 417: the eight 11-leaf streams whose item sizes DECREASE over 1,600 head steps (stage417_growth.py). Theorem B
# (notes §11) says bounded items are impossible, so a shrinking stream must turn around; or else the horizon-based
# permanence / the 300-step hnf cap misclassified the term. Trace each to K head steps: hnf reached? spine profile?
# are the items found at the short horizon still in place at the long one? what do the sizes do?
import sys, time
from poolguard import Pool
import stage416_hc as H
def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split(); pos = [0]
    def expr():
        t = None
        while pos[0] < len(toks) and toks[pos[0]] != ')':
            tok = toks[pos[0]]; pos[0] += 1
            if tok == '(':
                a = expr(); pos[0] += 1
            else: a = H.S
            t = a if t is None else H.app(t, a)
        return t
    return expr()
TERMS = ["S (S S S) S (S (S S) (S S))", "S S S (S (S S)) (S (S S)) S", "S (S S (S S)) S (S (S S) (S S))",
         "S (S (S S S)) S (S (S S) (S S))", "S (S S S S) S (S (S S) (S S))", "S S S (S (S S) (S S)) (S (S S))",
         "S (S S S) S (S (S S) (S S)) S", "S S S (S (S S)) (S (S S)) S S"]
def trace(args):
    s, K = args
    H.reset(); t = parse(s)
    us = H.head_items(t, K)
    if len(us) <= K: return (s, 'HNF REACHED', len(us) - 1, None, None, None, None)
    sp = [len(H.spine(u)) for u in us]
    short = H.permanent_items(t, 1600); long_ = H.permanent_items(t, K)
    same = long_[:len(short)] == short
    sz = [H.LV[c] for c in long_]
    runmax = []; m = 0
    for x in sz:
        m = max(m, x); runmax.append(m)
    # where does the running maximum move? list the item indices of new maxima
    newmax = [i for i in range(1, len(sz)) if runmax[i] > runmax[i - 1]]
    return (s, 'no-hnf', K, (min(sp[K // 2:]), min(sp), max(sp)), same, sz, newmax)
if __name__ == '__main__':
    K = int(sys.argv[1]); W = int(sys.argv[2])
    with Pool(W, initializer=H.init, initargs=(11,)) as p:
        for s, tag, k, spines, same, sz, newmax in p.imap_unordered(trace, [(s, K) for s in TERMS]):
            print(f"\n{s}: {tag} at K={k}; spine (min after K/2, min, max) {spines}; short-horizon items still in place: {same}")
            if sz:
                print(f"  items {len(sz)}; sizes head {sz[:16]}")
                print(f"  sizes tail {sz[-24:]}")
                print(f"  new running maxima at items {newmax[-12:]} (last of {len(newmax)}); overall max {max(sz)}, min {min(sz)}")
            sys.stdout.flush()
